import Mccfr.Cut
import Mccfr.Game.Nodes
namespace Cut

variable
  [Info I E P]
  {H : Type*}

/-- `origin` tells where every infoset lies: none above the horizon, and past it the label its player had there.
Past the horizon, then, no player forgets its label. -/
def
  Placed
    (origin : I → Option H)
    (cut    : Cut I H)
  :
    Prop
  :=
    match cut with
    | leaf _          => True
    | roll _ child    => ∀ e, (child e).Placed origin
    | move info child => origin info = none ∧ ∀ a, (child a).Placed origin
    | stop label rest => rest.Nodes fun info => origin info = some (label (Info.player info))

end Cut
