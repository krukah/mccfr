import Mccfr.Normal.Game
import Mccfr.Simplex
namespace Normal

/-- A game and each seat's policy at every epoch, from the row seat's side; `flip` gives the column seat's. -/
structure
  Play
    (Row : Type*)
    (Col : Type*)
    [Fintype Row]
    [Fintype Col]
  where
    game : Game Row Col
    rows : ℕ → Simplex Row
    cols : ℕ → Simplex Col

end Normal
