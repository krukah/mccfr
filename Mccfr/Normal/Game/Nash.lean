import Mccfr.Normal.Game
import Mccfr.Normal.View.Expected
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
      game.keep.expected h vill +
      game.flip.expected v hero ≤
      epsilon

end Normal.Game
