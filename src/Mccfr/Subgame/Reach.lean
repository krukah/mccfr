import Mccfr.Subgame
import Mccfr.Trunk.Arrival
namespace Subgame

variable
  [Info I E P]
  {S : Type*}
  [Fintype S]
  [DecidableEq S]
  (subgame : Subgame I S)

/-- How often a strategy enters the subgame at all. -/
noncomputable def
  reach
    (strategy : Strategy I)
  :
    ℝ
  :=
    ∑ state, subgame.trunk.arrival strategy state

/-- Play enters a subgame some of the time, if it enters at some state some of the time. -/
theorem
  reach_pos
    {strategy : Strategy I}
    (positive : 0 < subgame.trunk.arrival strategy)
  :
    0 < subgame.reach strategy
  :=
    Fintype.sum_pos positive

end Subgame
