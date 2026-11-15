import Mccfr.Extensive.Bounded
import Mccfr.Extensive.Matched
import Mccfr.Regret.Blackwell
namespace Extensive

variable
  {Info : Type*}
  {Edge : Type*}
  [CfrEdge Edge]
  [CfrInfo Info Edge]
  [DecidableEq Info]

/-- One infoset's share of the regret stays below its Blackwell bound. -/
theorem
  reach_mul_cumRegret_le
    (extensive  : Extensive Info)
    (comparator : Strategy Info)
    {range      : ℝ}
    (bounded    : extensive.Bounded range)
    (info       : Info)
    (epochs     : ℕ)
  :
    comparator.reach (extensive.past info) * (comparator info).density ⬝ᵥ
    Regret.cumRegret (fun t => extensive.current t info) (fun t => extensive.flow (extensive.current t) info) epochs ≤
    range * √(Fintype.card (Menu info) * epochs)
  :=
    by
    have edge := Classical.arbitrary (Menu info)
    have semipos : 0 ≤ range * √(Fintype.card (Menu info) * epochs) := by
      have spread : 0 ≤ range := by simpa using bounded 0 info edge edge
      positivity
    have matched := extensive.matched info
    have average := (comparator info).dotProduct_le fun a =>
      Regret.cumRegret_le _ _ matched (fun t => bounded t info) epochs a
    have scaled := mul_le_mul_of_nonneg_left average (comparator.reach_nonneg (extensive.past info))
    exact scaled.trans (mul_le_of_le_one_left semipos (comparator.reach_le_one (extensive.past info)))

end Extensive
