import Mccfr.Normal.Game
import Mccfr.Simplex
namespace Normal

/-- A game and each player's policy at every epoch, from the row player's side; `flip` gives the column player's. -/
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
