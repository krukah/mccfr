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
  flip_apply
    (game : Game Row Col)
    (row  : Row)
    (col  : Col)
  :
     game.flip col row =
    -game row col
  :=
    by
    rfl

theorem
  flip_flip
    (game : Game Row Col)
  :
    game.flip.flip = game
  :=
    by
    simp [flip]

theorem
  Bounded.flip
    {game    : Game Row Col}
    {bound   : ℝ}
    (bounded : game.Bounded bound)
  :
    game.flip.Bounded bound
  :=
    by
    intro col row
    rw [
      flip_apply,
      abs_neg
    ]
    exact bounded row col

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
      cfactual,
      cfactual,
      Matrix.neg_mulVec,
      dotProduct_neg,
      Matrix.mulVec_transpose,
      dotProduct_comm,
      Matrix.dotProduct_mulVec
    ]

end Normal.Game
