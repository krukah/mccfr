import Mccfr.Extensive
import Mccfr.State.Spec.Form.Cfactual
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]
  [DecidableEq I]

/-- Each infoset's counterfactual values, for the seat acting there. Rust: `Flow`. -/
noncomputable def
  flow
    (extensive : Extensive I)
    (strategy  : Strategy I)
  :
    Table I
  :=
    fun info => extensive.game.cfactual strategy (Info.seat info) 1 info

end Extensive
