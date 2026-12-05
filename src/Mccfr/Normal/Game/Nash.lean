import Mccfr.Normal.Game
import Mccfr.Normal.Game.Flip
namespace Normal.Game

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]

/-- Both players' best deviations together gain at most `epsilon`. -/
def
  IsNash
    (game    : Game Row Col)
    (epsilon : ℝ)
    (row     : Simplex Row)
    (col     : Simplex Col)
  :
    Prop
  :=
    ∀ h v,
      game.expected h col +
      game.flip.expected v row ≤
      epsilon

end Normal.Game
