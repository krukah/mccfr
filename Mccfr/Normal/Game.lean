import Mccfr.Normal.View
namespace Normal

/-- A two-seat zero-sum game: the row seat's payoffs. The column seat's are
their negated transpose (`Game.flip`), so the game is zero-sum by construction. -/
abbrev
  Game
    (Row : Type*)
    (Col : Type*)
  :=
    Matrix Row Col ℝ

namespace Game

variable
  {Row : Type*}
  {Col : Type*}

/-- The game as the row seat sees it. -/
abbrev
  keep
    (game : Game Row Col)
  :
    View Row Col
  :=
    game

/-- The game as the column seat sees it: what the row seat wins, it pays. -/
abbrev
  flip
    (game : Game Row Col)
  :
    View Col Row
  :=
    -game.transpose

theorem
  zerosum
    (game : Game Row Col)
    (row  : Row)
    (col  : Col)
  :
    game.keep row col + game.flip col row = 0
  :=
    by
    simp

end Game

end Normal
