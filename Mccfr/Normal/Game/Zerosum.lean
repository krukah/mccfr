import Mccfr.Normal.Game
namespace Normal.Game

variable
  {Row : Type*}
  {Col : Type*}

/-- The column player's payoff is the row player's, negated. -/
theorem
  flip_payoff
    (game : Game Row Col)
    (row  : Row)
    (col  : Col)
  :
     game.flip.payoff col row =
    -game.keep.payoff row col
  :=
    by
    linarith [game.zerosum row col]

end Normal.Game
