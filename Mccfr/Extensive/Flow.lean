import Mccfr.Extensive
import Mccfr.State.Spec.CfrGame.Cfactual
namespace Extensive

variable
  {Info : Type*}
  {Edge : Type*}
  [CfrEdge Edge]
  [CfrInfo Info Edge]
  [DecidableEq Info]

/-- Each infoset's counterfactual values, for the seat acting there. Rust: `Flow`. -/
noncomputable def
  flow
    (extensive  : Extensive Info)
    (strategy : Strategy Info)
  :
    Table Info
  :=
    fun info => extensive.game.cfactual strategy (CfrInfo.seat info) 1 info

end Extensive
