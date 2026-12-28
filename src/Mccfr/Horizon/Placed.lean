import Mccfr.Horizon
import Mccfr.Trunk.Nodes
namespace Horizon

variable
  [Info I E P]
  {S : Type*}
  {H : Type*}

/-- `origin` tells where every infoset lies: none above the horizon, and past it the label its player had there.
Past the horizon, then, no player forgets its label. -/
def
  Placed
    (horizon : Horizon I S H)
    (origin  : I → Option H)
  :
    Prop
  :=
    horizon.trunk.Nodes (fun info => origin info = none) ∧
    ∀ state, (horizon.rest state).Nodes fun info => origin info = some (horizon.label state (Info.player info))

end Horizon
