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
     game.flip col row =
    -game.keep row col
  :=
    by
    rfl

end Normal.Game
