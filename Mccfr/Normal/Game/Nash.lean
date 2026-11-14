import Mccfr.Normal.Game.Flip
import Mccfr.Normal.Game.Keep
import Mccfr.Normal.View.ExpectedValue
namespace Normal.Game

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]

/-- Both seats' best deviations together gain at most `epsilon`. -/
def
  Nash
    (game    : Game Hero Vill)
    (epsilon : ℝ)
    (hero    : Simplex Hero)
    (vill    : Simplex Vill)
  :
    Prop
  :=
    ∀ h v,
      game.keep.expectedValue h vill +
      game.flip.expectedValue v hero ≤
      epsilon

end Normal.Game
