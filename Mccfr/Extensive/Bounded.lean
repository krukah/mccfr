import Mccfr.Extensive.Flow
import Mccfr.State.Spec.CfrGame.Bounded
namespace Extensive

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]
  [DecidableEq Info]

/-- Perfect recall keeps an infoset's counterfactual values within twice the payoff bound of each other. -/
theorem
  abs_flow_sub_le
    (extensive : Extensive Info)
    (strategy  : Strategy Info)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (info      : Info)
    (former    : Menu info)
    (latter    : Menu info)
  :
    |extensive.flow strategy info former - extensive.flow strategy info latter| ≤ 2 * bound
  :=
    by
    have semipos := (abs_nonneg _).trans (extensive.game.abs_value_le strategy 0 bounded)
    have mass    := extensive.game.capped strategy (CfrInfo.seat info) extensive.past info _ 1 zero_le_one
      extensive.recalled
    have scaled  := mul_le_of_le_one_right semipos mass
    have first   := extensive.game.abs_cfactual_le strategy (CfrInfo.seat info) info former bounded 1 zero_le_one
    have second  := extensive.game.abs_cfactual_le strategy (CfrInfo.seat info) info latter bounded 1 zero_le_one
    unfold flow
    exact (abs_sub _ _).trans (by linarith)

end Extensive
