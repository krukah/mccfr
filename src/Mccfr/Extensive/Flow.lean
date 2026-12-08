import Mccfr.Extensive
import Mccfr.Game.Counterfactual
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

/-- Each infoset's counterfactual values, for the player acting there. -/
noncomputable def
  flow
    (extensive : Extensive I)
    (strategy  : Strategy I)
  :
    Table I
  :=
    fun info => extensive.game.counterfactual strategy (Info.player info) 1 info

end Extensive
