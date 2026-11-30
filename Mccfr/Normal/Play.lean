import Mccfr.Normal.Game
import Mccfr.Simplex
namespace Normal

/-- A game with each seat's policy at every epoch. Read it through `keep` or `flip`. -/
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
