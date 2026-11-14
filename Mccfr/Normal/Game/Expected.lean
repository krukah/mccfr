import Mccfr.Normal.Game.Zerosum
import Mccfr.Normal.View.Expected
namespace Normal.Game

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]

-- Exercise: `simp only [View.expected, View.cfactual, flip_payoff, dotProduct, Finset.mul_sum]`; `Finset.sum_comm`
theorem
  expected_flip
    (game : Game Hero Vill)
    (hero : Simplex Hero)
    (vill : Simplex Vill)
  :
     game.flip.expected vill hero =
    -game.keep.expected hero vill
  :=
    by
    sorry

end Normal.Game
