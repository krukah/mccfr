import Mccfr.Extensive.Trace
import Mccfr.Extensive.Trace.Error
import Mccfr.Regret.CumRegret
import Mccfr.Trace.Played
import Mccfr.Simplex.Prob.Hoeffding
import Mccfr.Simplex.Square
import Mccfr.Extensive.Trace.Deviation
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [DecidableEq I]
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
    Regret.cumRegret (fun t => run.played t info) (fun t => extensive.flow (run.played t) info) epochs -
    run.memory.regret info

/-- One recorded epoch adds its sampling error to the noise. -/
theorem
  noise_record
    (epoch : ℕ)
    (run   : Trace I)
    (flow  : Table I)
    (past  : Past I)
  :
    extensive.noise (epoch + 1)
      { memory := run.memory.update flow past
        played := Function.update run.played epoch run.memory.current } =
    extensive.noise epoch run +
    extensive.error run.memory.current flow
  :=
    by
    funext info
    simp only [
      noise,
      error,
      Regret.cumRegret,
      Memory.update,
      Pi.add_apply
    ]
    rw [
      Trace.sum_range_succ_update
        (measure := fun strategy => Regret.gain (strategy info) (extensive.flow strategy info))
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
    (sampler run.memory.current).mean
      (fun flow => measure (extensive.noise epoch run info edge + extensive.error run.memory.current flow info edge))
  :=
    by
    simp only [
      record,
      walk,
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
    (bounded : extensive.game.Bounded bound)
    (samples : extensive.Samples bound sampler)
    (info    : I)
    (edge    : Menu info)
    (scale   : ℝ)
    (epochs  : ℕ)
  :
    (extensive.trace sampler epochs).mean (fun run => Real.exp (scale * extensive.noise epochs run info edge)) ≤
    Real.exp ((scale * (4 * bound)) ^ 2 / 2 * epochs)
  :=
    by
    induction epochs with
    | zero =>
      simp [
        trace,
        Simplex.mean_pure,
        noise,
        Regret.cumRegret_zero
      ]
    | succ epoch previous =>
      refine (extensive.mean_trace_succ_le sampler (limit := fun run =>
        Real.exp ((scale * (4 * bound)) ^ 2 / 2) * Real.exp (scale * extensive.noise epoch run info edge))
        fun run => ?_).trans ?_
      · rw [extensive.mean_record_noise sampler epoch run info edge fun noise => Real.exp (scale * noise)]
        simp only [
          mul_add,
          Real.exp_add
        ]
        rw [
          Simplex.mean_const_mul,
          mul_comm
        ]
        exact mul_le_mul_of_nonneg_right
          (Simplex.mean_exp_le _
            (extensive.mean_error_eq_zero samples run.memory.current info edge)
            (fun flow drawn => extensive.abs_error_le _ bounded samples drawn info edge)
            scale)
          (Real.exp_nonneg _)
      rw [
        Simplex.mean_const_mul,
        Nat.cast_succ,
        mul_add_one,
        Real.exp_add,
        mul_comm
      ]
      exact mul_le_mul_of_nonneg_right previous (Real.exp_nonneg _)

/-- The noise's mean square grows at most linearly: each epoch's error is centered, so orthogonal, and adds at
most `(4 bound)²`. -/
theorem
  mean_noise_sq_le
    (bounded : extensive.game.Bounded bound)
    (samples : extensive.Samples bound sampler)
    (info    : I)
    (edge    : Menu info)
    (epochs  : ℕ)
  :
    (extensive.trace sampler epochs).mean (fun run => extensive.noise epochs run info edge ^ 2) ≤
    (4 * bound) ^ 2 * epochs
  :=
    by
    induction epochs with
    | zero =>
      simp [
        trace,
        Simplex.mean_pure,
        noise,
        Regret.cumRegret_zero
      ]
    | succ epoch previous =>
      refine (extensive.mean_trace_succ_le sampler (limit := fun run =>
        (4 * bound) ^ 2 + extensive.noise epoch run info edge ^ 2) fun run => ?_).trans ?_
      · rw [
          extensive.mean_record_noise sampler epoch run info edge fun noise => noise ^ 2,
          Simplex.mean_const_add_sq_of_mean_eq_zero _ _ (extensive.mean_error_eq_zero samples _ info edge),
          add_comm
        ]
        refine add_le_add (Simplex.mean_le_of_forall_le _ fun flow drawn => ?_) le_rfl
        exact sq_le_sq.mpr ((extensive.abs_error_le _ bounded samples drawn info edge).trans (le_abs_self _))
      rw [Simplex.mean_const_add]
      push_cast
      linarith

/-- The noise's mean size grows at most like the root of the epochs. -/
theorem
  mean_abs_noise_le
    (bounded : extensive.game.Bounded bound)
    (samples : extensive.Samples bound sampler)
    (info    : I)
    (edge    : Menu info)
    (epochs  : ℕ)
  :
    (extensive.trace sampler epochs).mean (fun run => |extensive.noise epochs run info edge|) ≤ 4 * bound * √epochs
  :=
    by
    have semipos := extensive.game.bound_nonneg (Info.player info) bounded
    exact (Simplex.mean_abs_le_sqrt_mean_sq _ _).trans (Real.sqrt_le_iff.mpr
      ⟨mul_nonneg (by linarith) (Real.sqrt_nonneg _),
       (extensive.mean_noise_sq_le bounded samples info edge epochs).trans_eq
         (by rw [mul_pow (4 * bound), Real.sq_sqrt (Nat.cast_nonneg _)])⟩)

variable
  [Fintype I]

/-- Chernoff's bound, over every edge and both signs: some noise exceeds `level` with probability at most the
Gaussians' moment generating functions over `exp (scale * level)`, for any `scale`: Markov's inequality on every
edge's moment generating functions, both signs, summed. -/
theorem
  prob_lt_abs_noise_le_div_exp
    (bounded : extensive.game.Bounded bound)
    (samples : extensive.Samples bound sampler)
    {scale   : ℝ}
    (semipos : 0 ≤ scale)
    (level   : ℝ)
    (epochs  : ℕ)
  :
    (extensive.trace sampler epochs).prob
      (fun run => ∃ choice : Choice I, level < |extensive.noise epochs run choice.1 choice.2|) ≤
    Fintype.card (Choice I) * (2 * Real.exp ((scale * (4 * bound)) ^ 2 / 2 * epochs)) / Real.exp (scale * level)
  :=
    by
    rw [
      le_div_iff₀ (Real.exp_pos _),
      mul_comm
    ]
    refine
      (mul_le_mul_of_nonneg_left (Simplex.prob_mono _ fun run _ ⟨choice, loud⟩ => ?_) (Real.exp_nonneg _)).trans
      (((extensive.trace sampler epochs).mul_prob_le_mean
        (measure := fun run => ∑ choice : Choice I,
          (Real.exp ( scale * extensive.noise epochs run choice.1 choice.2) +
           Real.exp (-scale * extensive.noise epochs run choice.1 choice.2)))
        (fun run => Finset.sum_nonneg fun choice _ => add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) _).trans ?_)
    · simp only [
        ← Finset.sum_fn,
        map_sum
      ]
      refine (Finset.sum_le_sum fun (choice : Choice I) _ => (map_add _ _ _).trans_le (add_le_add
        (extensive.mean_exp_noise_le bounded samples choice.1 choice.2   scale  epochs)
        (extensive.mean_exp_noise_le bounded samples choice.1 choice.2 (-scale) epochs))).trans_eq ?_
      simp only [
        Finset.sum_const,
        Finset.card_univ,
        nsmul_eq_mul,
        neg_mul,
        neg_sq,
        two_mul
      ]
    calc Real.exp (scale * level)
      _ ≤ Real.exp |scale * extensive.noise epochs run choice.1 choice.2| := by
        rw [
          abs_mul,
          abs_of_nonneg semipos
        ]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left loud.le semipos)
      _ ≤ _ := by
        simpa only [neg_mul] using Real.exp_abs_le (scale * extensive.noise epochs run choice.1 choice.2)
      _ ≤ _ :=
        Finset.single_le_sum (fun choice _ => add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
          (Finset.mem_univ choice)

/-- At the least scale and the deviation `range √(2 span log (2 count / risk))`, Chernoff's bound over `count`
edges and both signs is exactly `risk`. -/
theorem
  mul_exp_div_exp
    {count    : ℝ}
    {risk     : ℝ}
    {range    : ℝ}
    {span     : ℝ}
    (many     : 1 ≤ count)
    (risky    : 0 < risk)
    (unit     : risk ≤ 1)
    (positive : 0 < range)
    (elapsed  : 0 < span)
  :
    count *
    (2 * Real.exp ((√(2 * span * Real.log (2 * count / risk)) / span / range * range) ^ 2 / 2 * span)) /
    Real.exp (√(2 * span * Real.log (2 * count / risk)) / span / range *
      (range * √(2 * span * Real.log (2 * count / risk)))) =
    risk
  :=
    by
    have wide     : 0 ≤ Real.log (2 * count / risk) := Real.log_nonneg ((one_le_div risky).mpr (by linarith))
    have squared  := Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two elapsed.le) wide)
    have ratio    := div_mul_cancel₀ √(2 * span * Real.log (2 * count / risk)) elapsed.ne'
    have exponent :
        (√(2 * span * Real.log (2 * count / risk)) / span / range * range) ^ 2 / 2 * span -
        √(2 * span * Real.log (2 * count / risk)) / span / range * (range * √(2 * span * Real.log (2 * count / risk))) =
        -Real.log (2 * count / risk) := by
      rw [
        ← mul_assoc,
          div_mul_cancel₀ _ positive.ne'
      ]
      nlinarith
    rw [
        mul_div_assoc,
        mul_div_assoc,
      ← Real.exp_sub,
        exponent,
        Real.exp_neg,
        Real.exp_log (div_pos (by linarith) risky),
        inv_div,
      ← mul_assoc,
        mul_comm _ 2
    ]
    exact mul_div_cancel₀ risk (by linarith)

/-- Azuma–Hoeffding, over every edge and both signs: except with probability `risk`, no edge's noise exceeds
`4 bound √(2 epochs log (2 edges / risk))`. -/
theorem
  prob_lt_abs_noise_le
    (bounded  : extensive.game.Bounded bound)
    (samples  : extensive.Samples bound sampler)
    (positive : 0 < bound)
    (epochs   : ℕ)
    [NeZero epochs]
    {risk     : ℝ}
    (risky    : 0 < risk)
    (unit     : risk ≤ 1)
  :
    (extensive.trace sampler epochs).prob
      (fun run => ∃ choice : Choice I,
        deviation I bound epochs risk < |extensive.noise epochs run choice.1 choice.2|) ≤
    risk
  :=
    by
    have quartic : 0 < 4 * bound := by linarith
    have elapsed : (0 : ℝ) < epochs := Nat.cast_pos.mpr (NeZero.pos epochs)
    obtain empty | many := Nat.eq_zero_or_pos (Fintype.card (Choice I))
    · exact (Simplex.prob_nonpos _ fun _ _ ⟨choice, _⟩ => (Fintype.card_eq_zero_iff.mp empty).elim choice).trans
        risky.le
    · exact (extensive.prob_lt_abs_noise_le_div_exp bounded samples
        (scale := √(2 * epochs * Real.log (2 * Fintype.card (Choice I) / risk)) / epochs / (4 * bound))
        (div_nonneg (div_nonneg (Real.sqrt_nonneg _) elapsed.le) quartic.le) _ epochs).trans
        (mul_exp_div_exp (Nat.one_le_cast.mpr many) risky unit quartic elapsed).le

end Extensive
