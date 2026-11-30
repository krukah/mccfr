import Mccfr.Normal.Game.Zerosum
import Mccfr.Normal.View.Expected
namespace Normal.Game

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]

/-- The column seat's expected payoff is the row seat's, negated. -/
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
    rw [
      View.expected,
      View.expected,
      View.cfactual,
      View.cfactual,
      Matrix.neg_mulVec,
      dotProduct_neg,
      Matrix.mulVec_transpose,
      dotProduct_comm,
      Matrix.dotProduct_mulVec
    ]

end Normal.Game
