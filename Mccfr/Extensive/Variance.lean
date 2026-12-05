import Mccfr.Extensive.Error
import Mccfr.Lottery.Square
namespace Extensive

universe u v

variable
  {Info : Type u}
  {Edge : Type v}
  [Fintype Edge]
  [CfrInfo Info Edge]
  [DecidableEq Info]
  [DecidableEq Edge]

/-- One epoch adds at most `(4 bound)²` to the noise's mean square: its error is centered, so orthogonal. -/
theorem
  mean_record_le
    (extensive : Extensive Info)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epoch     : ℕ)
    (run       : Trace Info)
    (info      : Info)
    (edge      : Menu info)
  :
    (extensive.record epoch run).mean (fun after => extensive.noise (epoch + 1) after info edge ^ 2) ≤
    (4 * bound) ^ 2 + extensive.noise epoch run info edge ^ 2
  :=
    by
    have shifted : (extensive.record epoch run).mean (fun after => extensive.noise (epoch + 1) after info edge ^ 2) =
        (extensive.sample run.memory.current).mean
          (fun flow =>
            (extensive.noise epoch run info edge + extensive.error run.memory.current flow info edge) ^ 2) := by
      simp only [
        record,
        walk,
        Lottery.mean_map,
        noise_record,
        Pi.add_apply
      ]
    rw [
      shifted,
      Lottery.mean_const_add_sq_of_mean_eq_zero _ _ (extensive.mean_error_eq_zero run.memory.current info edge),
      add_comm
    ]
    refine add_le_add (Lottery.mean_le_of_forall_le _ fun flow drawn => ?_) le_rfl
    exact sq_le_sq.mpr ((extensive.abs_error_le _ bounded drawn info edge).trans (le_abs_self _))

/-- The noise's mean square grows at most linearly: `(4 bound)²` per epoch. -/
theorem
  mean_noise_sq_le
    (extensive : Extensive Info)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (info      : Info)
    (edge      : Menu info)
    (epochs    : ℕ)
  :
    (extensive.trace epochs).mean (fun run => extensive.noise epochs run info edge ^ 2) ≤
    (4 * bound) ^ 2 * epochs
  :=
    by
    induction epochs with
    | zero =>
      simp [
        trace,
        Lottery.mean_pure,
        noise,
        Regret.cumRegret_zero
      ]
    | succ epoch previous =>
      calc (extensive.trace (epoch + 1)).mean (fun run => extensive.noise (epoch + 1) run info edge ^ 2)
        _ = (extensive.trace epoch).mean (fun run =>
              (extensive.record epoch run).mean (fun after => extensive.noise (epoch + 1) after info edge ^ 2)) := by
          rw [
            trace,
            Lottery.mean_bind
          ]
        _ ≤ (extensive.trace epoch).mean (fun run => (4 * bound) ^ 2 + extensive.noise epoch run info edge ^ 2) :=
          Lottery.mean_mono _ fun run _ => extensive.mean_record_le bounded epoch run info edge
        _ = (4 * bound) ^ 2 + (extensive.trace epoch).mean (fun run => extensive.noise epoch run info edge ^ 2) :=
          Lottery.mean_const_add _ _ _
        _ ≤ (4 * bound) ^ 2 + (4 * bound) ^ 2 * epoch :=
          add_le_add le_rfl previous
        _ = (4 * bound) ^ 2 * (epoch + 1 : ℕ) := by
          push_cast
          ring

/-- The noise's mean size grows at most like the root of the epochs. -/
theorem
  mean_abs_noise_le
    (extensive : Extensive Info)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (info      : Info)
    (edge      : Menu info)
    (epochs    : ℕ)
  :
    (extensive.trace epochs).mean (fun run => |extensive.noise epochs run info edge|) ≤ 4 * bound * √epochs
  :=
    by
    have semipos := (abs_nonneg _).trans (extensive.game.abs_value_le Strategy.uniform 0 bounded)
    have root    : √((4 * bound) ^ 2 * epochs) = 4 * bound * √epochs := by
      rw [
        Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by linarith)
      ]
    have limited := Real.sqrt_le_sqrt (extensive.mean_noise_sq_le bounded info edge epochs)
    exact (Lottery.mean_abs_le_sqrt_mean_sq _ _).trans (root ▸ limited)

end Extensive
