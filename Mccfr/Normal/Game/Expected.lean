import Mccfr.Normal.Game.Zerosum
import Mccfr.Normal.View.Expected
namespace Normal.Game

variable
  {Row : Type*}
  {Col : Type*}
  [CfrEdge Row]
  [CfrEdge Col]

-- Exercise: `simp only [View.expected, View.cfactual, flip_payoff, dotProduct, Finset.mul_sum]`; `Finset.sum_comm`
theorem
  expected_flip
    (game : Game Row Col)
    (row  : Simplex Row)
    (col  : Simplex Col)
  :
     game.flip.expected col row =
    -game.keep.expected row col
  :=
    by
    sorry

end Normal.Game
