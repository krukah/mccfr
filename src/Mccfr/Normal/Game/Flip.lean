import Mccfr.Normal.Game.Expected
namespace Normal.Game

variable
  {Row : Type*}
  {Col : Type*}

/-- The game as the other player sees it: what one player wins, the other pays. -/
abbrev
  flip
    (game : Game Row Col)
  :
    Game Col Row
  :=
    -game.transpose

theorem
  expected_flip
    [Fintype Row]
    [Fintype Col]
    (game : Game Row Col)
    (row  : Simplex Row)
    (col  : Simplex Col)
  :
     game.flip.expected col row =
    -game.expected row col
  :=
    by
    rw [
      expected,
      expected,
      Matrix.neg_mulVec,
      dotProduct_neg,
      Matrix.mulVec_transpose,
      dotProduct_comm,
      Matrix.dotProduct_mulVec
    ]

end Normal.Game
