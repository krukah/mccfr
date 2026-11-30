import Mccfr.Normal.Game
import Mccfr.Normal.View.Expected
namespace Normal.Game

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]

/-- Both seats' best deviations together gain at most `epsilon`. -/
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
      game.keep.expected h col +
      game.flip.expected v row ≤
      epsilon

end Normal.Game
