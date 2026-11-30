import Mccfr.State.Spec.CfrGame
import Mccfr.State.Spec.CfrTurn
namespace CfrGame

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]

/-- Who acts at the root, forgetting what they act on. Rust: `CfrGame::turn`. -/
def
  turn
    (game : CfrGame Info)
  :
    CfrTurn 2
  :=
    match game with
    | ending _      => CfrTurn.ending
    | chance _ _    => CfrTurn.chance
    | choice info _ => CfrTurn.choice (CfrInfo.seat info)

end CfrGame
