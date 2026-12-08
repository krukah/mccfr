import Mccfr.Extensive.Bounded
import Mccfr.Extensive.Samples
import Mccfr.Simplex.Mean
import Mccfr.Regret.Gain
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

/-- What a sampled flow misses of the exact gains at every infoset. -/
noncomputable def
  error
    (extensive : Extensive I)
    (strategy  : Strategy I)
    (flow      : Table I)
  :
    Table I
  :=
    fun info =>
    Regret.gain (strategy info) (extensive.flow strategy info) -
    Regret.gain (strategy info) (flow                    info)

/-- Unbiased sampling: the sampling error is zero on average. -/
theorem
  mean_error_eq_zero
    (extensive : Extensive I)
    {sampler   : Sampler I}
    {bound     : ℝ}
    (samples   : extensive.Samples bound sampler)
    (strategy  : Strategy I)
    (info      : I)
    (edge      : Menu info)
  :
    (sampler strategy).mean (fun flow => extensive.error strategy flow info edge) = 0
  :=
    by
    have linear : IsLinearMap ℝ fun flow : Table I => Regret.gain (strategy info) (flow info) edge :=
      (LinearMap.comp
        (LinearMap.proj edge)
        (LinearMap.comp
          (Regret.gain (strategy info))
          (LinearMap.proj (R := ℝ) (φ := fun i : I => Weights (Menu i)) info))).isLinear
    simp only [
      error,
      Pi.sub_apply
    ]
    rw [
      ← Pi.sub_def,
      map_sub,
      Simplex.mean_const,
      Simplex.mean_of_isLinearMap linear,
      samples.mean_eq_flow,
      sub_self
    ]

/-- Every sampled flow misses each exact gain by at most four times the reward bound. -/
theorem
  abs_error_le
    (extensive : Extensive I)
    {sampler   : Sampler I}
    (strategy  : Strategy I)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (samples   : extensive.Samples bound sampler)
    {flow      : Table I}
    (drawn     : flow ∈ (sampler strategy).support)
    (info      : I)
    (edge      : Menu info)
  :
    |extensive.error strategy flow info edge| ≤ 4 * bound
  :=
    by
    have exact   := Regret.abs_gain_le (strategy info) (extensive.diam_range_flow_le strategy bounded info) edge
    have sampled := Regret.abs_gain_le (strategy info) (diam_range_le_of_samples samples strategy drawn info) edge
    simp only [
      error,
      Pi.sub_apply
    ]
    exact (abs_sub _ _).trans (by linarith)

end Extensive
