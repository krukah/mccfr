import Mccfr.Extensive.Bounded
import Mccfr.Extensive.Sample
import Mccfr.Simplex.Mean
import Mccfr.Regret.Gain
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]
  [DecidableEq I]
  [DecidableEq E]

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
    (strategy  : Strategy I)
    (info      : I)
    (edge      : Menu info)
  :
    (extensive.sample strategy).mean (fun flow => extensive.error strategy flow info edge) = 0
  :=
    by
    have linear : IsLinearMap ℝ fun flow : Table I => Regret.gain (strategy info) (flow info) edge := by
      refine ⟨fun former latter => ?_, fun scale flow => ?_⟩
      · simp only [
          Regret.gain,
          Pi.add_apply,
          dotProduct_add
        ]
        ring
      · simp only [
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
      Simplex.mean_sub,
      Simplex.mean_const,
      Simplex.mean_of_isLinearMap linear,
      mean_sample,
      sub_self
    ]

/-- Every sampled flow misses each exact gain by at most four times the payoff bound. -/
theorem
  abs_error_le
    (extensive : Extensive I)
    (strategy  : Strategy I)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    {flow      : Table I}
    (drawn     : flow ∈ (extensive.sample strategy).support)
    (info      : I)
    (edge      : Menu info)
  :
    |extensive.error strategy flow info edge| ≤ 4 * bound
  :=
    by
    have exact   := Regret.abs_gain_le (strategy info) (extensive.diam_range_flow_le   strategy bounded       info) edge
    have sampled := Regret.abs_gain_le (strategy info) (extensive.diam_range_sample_le strategy bounded drawn info) edge
    simp only [
      error,
      Pi.sub_apply
    ]
    exact (abs_sub _ _).trans (by linarith)

end Extensive
