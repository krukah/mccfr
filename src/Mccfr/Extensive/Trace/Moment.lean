import Mccfr.Extensive.Trace.Noise
import Mccfr.Simplex.Prob.Hoeffding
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

/-- One epoch multiplies the noise's moment generating function by a Gaussian's, at most: its error is centered
and within `4 bound`, so Hoeffding's lemma applies. -/
theorem
  mean_record_exp_le
    (extensive : Extensive I)
    {sampler   : Sampler I}
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (samples   : extensive.Samples bound sampler)
    (epoch     : ℕ)
    (run       : Trace I)
    (info      : I)
    (edge      : Menu info)
    (scale     : ℝ)
  :
    (extensive.record sampler epoch run).mean
      (fun after => Real.exp (scale * extensive.noise (epoch + 1) after info edge)) ≤
    Real.exp (scale * extensive.noise epoch run info edge) * Real.exp ((scale * (4 * bound)) ^ 2 / 2)
  :=
    by
    have shifted :
        (extensive.record sampler epoch run).mean
          (fun after => Real.exp (scale * extensive.noise (epoch + 1) after info edge)) =
        (sampler run.memory.current).mean
          (fun flow =>
            Real.exp (scale * extensive.noise epoch run info edge) *
            Real.exp (scale * extensive.error run.memory.current flow info edge)) := by
      simp only [
        record,
        walk,
        Simplex.mean_map,
        noise_record,
        Pi.add_apply,
        mul_add,
        Real.exp_add
      ]
    rw [
      shifted,
      Simplex.mean_const_mul
    ]
    exact mul_le_mul_of_nonneg_left
      (Simplex.mean_exp_le _
        (extensive.mean_error_eq_zero samples run.memory.current info edge)
        (fun flow drawn => extensive.abs_error_le _ bounded samples drawn info edge)
        scale)
      (Real.exp_nonneg _)

/-- The noise's moment generating function stays below a Gaussian's whose variance grows by `(4 bound)²` per
epoch: the exponential supermartingale of Azuma and Hoeffding. -/
theorem
  mean_exp_noise_le
    (extensive : Extensive I)
    {sampler   : Sampler I}
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (samples   : extensive.Samples bound sampler)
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
    | zero =>
      simp [
        trace,
        Simplex.mean_pure,
        noise,
        Regret.cumRegret_zero
      ]
    | succ epoch previous =>
      calc (extensive.trace sampler (epoch + 1)).mean
            (fun run => Real.exp (scale * extensive.noise (epoch + 1) run info edge))
        _ = (extensive.trace sampler epoch).mean (fun run =>
              (extensive.record sampler epoch run).mean
                (fun after => Real.exp (scale * extensive.noise (epoch + 1) after info edge))) := by
          rw [
            trace,
            Simplex.mean_bind
          ]
        _ ≤ (extensive.trace sampler epoch).mean (fun run =>
              Real.exp ((scale * (4 * bound)) ^ 2 / 2) * Real.exp (scale * extensive.noise epoch run info edge)) :=
          Simplex.mean_mono _ fun run _ =>
            (extensive.mean_record_exp_le bounded samples epoch run info edge scale).trans_eq (mul_comm _ _)
        _ = Real.exp ((scale * (4 * bound)) ^ 2 / 2) *
            (extensive.trace sampler epoch).mean (fun run => Real.exp (scale * extensive.noise epoch run info edge)) :=
          Simplex.mean_const_mul _ _ _
        _ ≤ Real.exp ((scale * (4 * bound)) ^ 2 / 2) * Real.exp ((scale * (4 * bound)) ^ 2 / 2 * epoch) :=
          mul_le_mul_of_nonneg_left previous (Real.exp_nonneg _)
        _ = Real.exp ((scale * (4 * bound)) ^ 2 / 2 * (epoch + 1 : ℕ)) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring

end Extensive
