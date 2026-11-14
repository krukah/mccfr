import Mccfr.Normal.Game.Flip
import Mccfr.Normal.Game.Keep
import Mccfr.Normal.View.ExpectedValue
namespace Normal.Game

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]

-- Exercise: `simp only [View.expectedValue, View.cfactual, flip, keep, dotProduct, Finset.mul_sum]`; `Finset.sum_comm`
theorem
  expectedValue_flip
    (game : Game Hero Vill)
    (hero : Simplex Hero)
    (vill : Simplex Vill)
  :
    game.flip.expectedValue vill hero = -game.keep.expectedValue hero vill
  :=
    by
    sorry

end Normal.Game
