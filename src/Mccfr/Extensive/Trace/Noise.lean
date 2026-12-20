import Mccfr.Extensive.Trace
import Mccfr.Extensive.Trace.Error
import Mccfr.Simplex.Square
import Mccfr.Simplex.Prob.Hoeffding
namespace Extensive

variable
  [Info I E P]
  (extensive : Extensive I)

/-- What a run's stored regret misses: the exact cumulative regret of what it played, minus the stored. -/
noncomputable def
  noise
    (epochs : ℕ)
    (run    : Trace I)
  :
    Table I
  :=
    fun info =>
    Regret.cumulativeRegret (fun t => run.played t info) (fun t => extensive.counterfactualTable (run.played t) info)
      epochs -
    run.memory.regret info

/-- One recorded epoch adds its sampling error to the noise. -/
theorem
  noise_record
    (epoch : ℕ)
    (run   : Trace I)
    (table : Table I)
    (past  : InfosetPast I)
  :
    extensive.noise (epoch + 1)
      { memory := run.memory.update table past
        played := Function.update run.played epoch run.memory.currentStrategy } =
    extensive.noise epoch run +
    extensive.error run.memory.currentStrategy table
  :=
    by
    funext info
    simp only [
      noise,
      error,
      Regret.cumulativeRegret,
      Memory.update,
      Pi.add_apply
    ]
    rw [
      Trace.sum_range_succ_update
        (measure := fun strategy =>
          Regret.instantaneousRegret (strategy info) (extensive.counterfactualTable strategy info))
    ]
    abel

/-- One recorded epoch moves an edge's noise by its sampling error, under any measure. -/
theorem
  mean_record_noise
    (sampler : Sampler I)
    (epoch   : ℕ)
    (run     : Trace I)
    (info    : I)
    (edge    : Menu info)
    (measure : ℝ → ℝ)
  :
    (extensive.record sampler epoch run).mean (fun after => measure (extensive.noise (epoch + 1) after info edge)) =
    (sampler run.memory.currentStrategy).mean
      (fun table =>
        measure (extensive.noise epoch run info edge + extensive.error run.memory.currentStrategy table info edge))
  :=
    by
    simp only [
      record_eq_map,
      mccfrStep_eq_map,
      Simplex.mean_map,
      noise_record,
      Pi.add_apply
    ]

variable
  {sampler : Sampler I}
  {bound : ℝ}

/-- The noise's moment generating function stays below a Gaussian's whose variance grows by `(4 bound)²` per
epoch: the exponential supermartingale of Azuma and Hoeffding. Each epoch's error is centered and within
`4 bound`, so Hoeffding's lemma applies. -/
theorem
  mean_exp_noise_le
    (bounded   : extensive.game.Bounded bound)
    (estimates : extensive.Estimates bound sampler)
    (info      : I)
    (edge      : Menu info)
    (scale     : ℝ)
    (epochs    : ℕ)
  :
    (extensive.trace sampler epochs).mean (fun run => Real.exp (scale * extensive.noise epochs run info edge)) ≤
    Real.exp ((scale * (4 * bound)) ^ 2 / 2 * epochs)
  :=
    by
    induction epochs with
    | zero => simp [trace, noise, Regret.cumulativeRegret_zero]
    | succ epoch previous =>
      refine (extensive.mean_trace_succ_le sampler (limit := fun run =>
        Real.exp ((scale * (4 * bound)) ^ 2 / 2) * Real.exp (scale * extensive.noise epoch run info edge))
        fun run => ?_).trans ?_
      · rw [extensive.mean_record_noise sampler epoch run info edge fun noise => Real.exp (scale * noise)]
        simp only [
          mul_add,
          Real.exp_add,
          Simplex.mean_const_mul
        ]
        linear_combination Real.exp (scale * extensive.noise epoch run info edge) * Simplex.mean_exp_le _
          (extensive.mean_error_eq_zero estimates run.memory.currentStrategy info edge)
          (fun table drawn => extensive.abs_error_le _ bounded estimates drawn info edge) scale
      rw [
        Simplex.mean_const_mul,
        Nat.cast_succ,
        mul_add_one,
        Real.exp_add
      ]
      linear_combination Real.exp ((scale * (4 * bound)) ^ 2 / 2) * previous

/-- The noise's mean square grows at most linearly: each epoch's error is centered, so orthogonal, and adds at
most `(4 bound)²`. -/
theorem
  mean_noise_sq_le
    (bounded   : extensive.game.Bounded bound)
    (estimates : extensive.Estimates bound sampler)
    (info      : I)
    (edge      : Menu info)
    (epochs    : ℕ)
  :
    (extensive.trace sampler epochs).mean (fun run => extensive.noise epochs run info edge ^ 2) ≤
    (4 * bound) ^ 2 * epochs
  :=
    by
    induction epochs with
    | zero => simp [trace, noise, Regret.cumulativeRegret_zero]
    | succ epoch previous =>
      refine (extensive.mean_trace_succ_le sampler (limit := fun run =>
        (4 * bound) ^ 2 + extensive.noise epoch run info edge ^ 2) fun run => ?_).trans ?_
      · rw [
          extensive.mean_record_noise sampler epoch run info edge fun noise => noise ^ 2,
          Simplex.mean_const_add_sq_of_mean_eq_zero _ _ (extensive.mean_error_eq_zero estimates _ info edge),
          add_comm
        ]
        refine add_le_add (Simplex.mean_le_of_forall_le _ fun table drawn => ?_) le_rfl
        exact sq_le_sq.mpr ((extensive.abs_error_le _ bounded estimates drawn info edge).trans (le_abs_self _))
      rw [Simplex.mean_const_add]
      push_cast
      linarith

/-- The noise's mean size grows at most like the root of the epochs. -/
theorem
  mean_abs_noise_le
    (bounded   : extensive.game.Bounded bound)
    (estimates : extensive.Estimates bound sampler)
    (info      : I)
    (edge      : Menu info)
    (epochs    : ℕ)
  :
    (extensive.trace sampler epochs).mean (fun run => |extensive.noise epochs run info edge|) ≤ 4 * bound * √epochs
  :=
    by
    have semipos : 0 ≤ 4 * bound * √epochs :=
      mul_nonneg (by linarith [extensive.game.bound_nonneg (Info.player info) bounded]) (Real.sqrt_nonneg _)
    have square  :
        (extensive.trace sampler epochs).mean (fun run => extensive.noise epochs run info edge ^ 2)
          ≤ (4 * bound * √epochs) ^ 2 :=
      (extensive.mean_noise_sq_le bounded estimates info edge epochs).trans_eq
        (by rw [mul_pow (4 * bound), Real.sq_sqrt (Nat.cast_nonneg _)])
    exact (Simplex.mean_abs_le_sqrt_mean_sq _ _).trans (Real.sqrt_le_iff.mpr ⟨semipos, square⟩)

end Extensive
