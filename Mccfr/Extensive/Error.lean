import Mccfr.Extensive.Bounded
import Mccfr.Extensive.Noise
import Mccfr.Extensive.Sample
import Mccfr.Lottery.Mean
namespace Extensive

universe u v

variable
  {Info : Type u}
  {Edge : Type v}
  [Fintype Edge]
  [CfrInfo Info Edge]
  [DecidableEq Info]
  [DecidableEq Edge]

/-- Unbiased sampling: the sampling error is zero on average. -/
theorem
  mean_error_eq_zero
    (extensive : Extensive Info)
    (strategy  : Strategy Info)
    (info      : Info)
    (edge      : Menu info)
  :
    (extensive.sample strategy).mean (fun flow => extensive.error strategy flow info edge) = 0
  :=
    by
    have linear : IsLinearMap ℝ fun flow : Table Info => Regret.gain (strategy info) (flow info) edge := by
      constructor
      · intro former latter
        simp only [
          Regret.gain,
          Pi.add_apply,
          dotProduct_add
        ]
        ring
      · intro scale flow
        simp only [
          Regret.gain,
          Pi.smul_apply,
          dotProduct_smul,
          smul_eq_mul
        ]
        ring
    simp only [
      error,
      Pi.sub_apply
    ]
    rw [
      Lottery.mean_sub,
      Lottery.mean_const,
      Lottery.mean_of_isLinearMap linear,
      expect_sample,
      sub_self
    ]

/-- Every sampled flow misses each exact gain by at most four times the payoff bound. -/
theorem
  abs_error_le
    (extensive : Extensive Info)
    (strategy  : Strategy Info)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    {flow      : Table Info}
    (drawn     : flow ∈ (extensive.sample strategy).support)
    (info      : Info)
    (edge      : Menu info)
  :
    |extensive.error strategy flow info edge| ≤ 4 * bound
  :=
    by
    have exact   := Regret.abs_gain_le (strategy info) (extensive.abs_flow_sub_le   strategy bounded       info) edge
    have sampled := Regret.abs_gain_le (strategy info) (extensive.abs_sample_sub_le strategy bounded drawn info) edge
    simp only [
      error,
      Pi.sub_apply
    ]
    exact (abs_sub _ _).trans (by linarith)

end Extensive
