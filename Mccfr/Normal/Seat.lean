import Mccfr.Normal.View
import Mccfr.Simplex
namespace Normal

/-- A play as one seat sees it: its view of the game, its policies, and the other seat's. -/
structure
  Seat
    (Row : Type*)
    (Col : Type*)
    [CfrEdge Row]
    [CfrEdge Col]
  extends
    View Row Col
  where
    rows : ℕ → Simplex Row
    cols : ℕ → Simplex Col

end Normal
