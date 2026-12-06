import Mccfr.Extensive.Flow
import Mccfr.Game.Counterfactual.Bounded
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

/-- Perfect recall keeps an infoset's counterfactual values within twice the reward bound of each other. -/
theorem
  diam_range_flow_le
    (extensive : Extensive I)
    (strategy  : Strategy I)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (info      : I)
  :
    Metric.diam (Set.range (extensive.flow strategy info)) ≤ 2 * bound
  :=
    by
    have semipos := (abs_nonneg _).trans (extensive.game.abs_value_le strategy (Info.player info) bounded)
    have mass    := extensive.game.capped strategy (Info.player info) extensive.past info _ 1 zero_le_one
      extensive.recalled
    have scaled  := mul_le_of_le_one_right semipos mass
    refine Weights.diam_range_le_of_forall_abs_le _ fun e => ?_
    exact (extensive.game.dominated strategy (Info.player info) bound info e bounded 1 zero_le_one).trans scaled

end Extensive
