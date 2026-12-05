import Mccfr.Normal.Game
import Mccfr.Simplex
namespace Normal

/-- A play as one seat sees it: its game, its policies, and the other seat's. -/
structure
  Seat
    (Row : Type*)
    (Col : Type*)
    [Fintype Row]
    [Fintype Col]
  where
    game : Game Row Col
    rows : ℕ → Simplex Row
    cols : ℕ → Simplex Col

end Normal
