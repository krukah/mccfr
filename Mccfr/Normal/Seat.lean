import Mccfr.Normal.View
import Mccfr.Simplex
namespace Normal

/-- A play as one seat sees it: its view of the game, its policies, and the other seat's. -/
structure
  Seat
    (Hero : Type*)
    (Vill : Type*)
    [CfrEdge Hero]
    [CfrEdge Vill]
  extends
    View Hero Vill
  where
    heros : ℕ → Simplex Hero
    vills : ℕ → Simplex Vill

end Normal
