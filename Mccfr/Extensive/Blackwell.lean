import Mccfr.Extensive.Bounded
import Mccfr.Extensive.Matched
import Mccfr.Regret.Blackwell
namespace Extensive

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]
  [DecidableEq Info]

/-- One infoset's share of the regret stays below its Blackwell bound. -/
theorem
  reach_mul_cumRegret_le
    (extensive  : Extensive Info)
    (comparator : Strategy Info)
    {bound      : ℝ}
    (bounded    : extensive.game.Bounded bound)
    (info       : Info)
    (epochs     : ℕ)
  :
    comparator.reach (extensive.past info) *
    (comparator info).density ⬝ᵥ
    Regret.cumRegret (fun t => extensive.current t info) (fun t => extensive.flow (extensive.current t) info) epochs ≤
    2 * bound * √(Fintype.card (Menu info) * epochs)
  :=
    by
    have edge    := Classical.arbitrary (Menu info)
    have semipos : 0 ≤ 2 * bound * √(Fintype.card (Menu info) * epochs) := by
      have spread := (abs_nonneg _).trans (extensive.abs_flow_sub_le (extensive.current 0) bounded info edge edge)
      positivity
    have matched := extensive.matched_current info
    have average := (comparator info).dotProduct_le_of_forall_le fun a =>
      Regret.cumRegret_le _ _ matched (fun t => extensive.abs_flow_sub_le (extensive.current t) bounded info) epochs a
    have scaled  := mul_le_mul_of_nonneg_left average (comparator.reach_nonneg (extensive.past info))
    exact scaled.trans (mul_le_of_le_one_left semipos (comparator.reach_le_one (extensive.past info)))

end Extensive
