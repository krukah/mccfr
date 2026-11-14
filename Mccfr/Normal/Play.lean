import Mccfr.Normal.Game
import Mccfr.Simplex
namespace Normal

/-- A game with each seat's policy at every epoch. Read it through `keep` or `flip`. -/
structure
  Play
    (Hero : Type*)
    (Vill : Type*)
    [CfrEdge Hero]
    [CfrEdge Vill]
  where
    game  : Game Hero Vill
    heros : ℕ → Simplex Hero
    vills : ℕ → Simplex Vill

end Normal
