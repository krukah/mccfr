import Mccfr.Strategy.DotProduct
import Mccfr.Extensive.Bounded
import Mccfr.Extensive.Solve.Matched
import Mccfr.Regret.Blackwell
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

/-- One infoset's share of the regret stays below its Blackwell bound. -/
theorem
  reach_mul_cumRegret_le
    (extensive  : Extensive I)
    (comparator : Strategy I)
    {bound      : ℝ}
    (bounded    : extensive.game.Bounded bound)
    (info       : I)
    (epochs     : ℕ)
  :
    comparator.reach (extensive.past info) *
    (comparator info).density ⬝ᵥ
    Regret.cumRegret (fun t => extensive.played t info) (fun t => extensive.flow (extensive.played t) info) epochs ≤
    2 * bound * √(Fintype.card (Menu info) * epochs)
  :=
    by
    have spread  := fun t => extensive.diam_range_flow_le (extensive.played t) bounded info
    have semipos : 0 ≤ 2 * bound * √(Fintype.card (Menu info) * epochs) := by
      have nonneg := Metric.diam_nonneg.trans (spread 0)
      positivity
    have matched := extensive.matched_current info
    exact comparator.reach_mul_dotProduct_le_of_forall_le (extensive.past info) info semipos fun a =>
      Regret.cumRegret_le _ _ matched spread epochs a

end Extensive
