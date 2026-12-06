import Mccfr.Extensive.Trace.Noise
import Mccfr.Simplex.Square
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

/-- One epoch adds at most `(4 bound)²` to the noise's mean square: its error is centered, so orthogonal. -/
theorem
  mean_record_le
    (extensive : Extensive I)
    {sampler   : Sampler I}
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (samples   : extensive.Samples bound sampler)
    (epoch     : ℕ)
    (run       : Trace I)
    (info      : I)
    (edge      : Menu info)
  :
    (extensive.record sampler epoch run).mean (fun after => extensive.noise (epoch + 1) after info edge ^ 2) ≤
    (4 * bound) ^ 2 + extensive.noise epoch run info edge ^ 2
  :=
    by
    have shifted :
        (extensive.record sampler epoch run).mean (fun after => extensive.noise (epoch + 1) after info edge ^ 2) =
        (sampler run.memory.current).mean
          (fun flow =>
            (extensive.noise epoch run info edge + extensive.error run.memory.current flow info edge) ^ 2) := by
      simp only [
        record,
        walk,
        Simplex.mean_map,
        noise_record,
        Pi.add_apply
      ]
    rw [
      shifted,
      Simplex.mean_const_add_sq_of_mean_eq_zero _ _ (extensive.mean_error_eq_zero samples run.memory.current info edge),
      add_comm
    ]
    refine add_le_add (Simplex.mean_le_of_forall_le _ fun flow drawn => ?_) le_rfl
    exact sq_le_sq.mpr ((extensive.abs_error_le _ bounded samples drawn info edge).trans (le_abs_self _))

/-- The noise's mean square grows at most linearly: `(4 bound)²` per epoch. -/
theorem
  mean_noise_sq_le
    (extensive : Extensive I)
    {sampler   : Sampler I}
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (samples   : extensive.Samples bound sampler)
    (info      : I)
    (edge      : Menu info)
    (epochs    : ℕ)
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
      calc (extensive.trace sampler (epoch + 1)).mean (fun run => extensive.noise (epoch + 1) run info edge ^ 2)
        _ = (extensive.trace sampler epoch).mean (fun run =>
              (extensive.record sampler epoch run).mean
                (fun after => extensive.noise (epoch + 1) after info edge ^ 2)) := by
          rw [
            trace,
            Simplex.mean_bind
          ]
        _ ≤ (extensive.trace sampler epoch).mean
              (fun run => (4 * bound) ^ 2 + extensive.noise epoch run info edge ^ 2) :=
          Simplex.mean_mono _ fun run _ => extensive.mean_record_le bounded samples epoch run info edge
        _ = (4 * bound) ^ 2 +
            (extensive.trace sampler epoch).mean (fun run => extensive.noise epoch run info edge ^ 2) :=
          Simplex.mean_const_add _ _ _
        _ ≤ (4 * bound) ^ 2 + (4 * bound) ^ 2 * epoch :=
          add_le_add le_rfl previous
        _ = (4 * bound) ^ 2 * (epoch + 1 : ℕ) := by
          push_cast
          ring

/-- The noise's mean size grows at most like the root of the epochs. -/
theorem
  mean_abs_noise_le
    (extensive : Extensive I)
    {sampler   : Sampler I}
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (samples   : extensive.Samples bound sampler)
    (info      : I)
    (edge      : Menu info)
    (epochs    : ℕ)
  :
    (extensive.trace sampler epochs).mean (fun run => |extensive.noise epochs run info edge|) ≤ 4 * bound * √epochs
  :=
    by
    have semipos := (abs_nonneg _).trans (extensive.game.abs_value_le Strategy.uniform (Info.player info) bounded)
    have root    : √((4 * bound) ^ 2 * epochs) = 4 * bound * √epochs := by
      rw [
        Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by linarith)
      ]
    have limited := Real.sqrt_le_sqrt (extensive.mean_noise_sq_le bounded samples info edge epochs)
    exact (Simplex.mean_abs_le_sqrt_mean_sq _ _).trans (root ▸ limited)

end Extensive
