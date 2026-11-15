import Mccfr.Normal.Game
namespace Normal.Game

variable
  {Row : Type*}
  {Col : Type*}

/-- The zero-sum game of a payoff matrix: the column player pays what the row player wins. -/
def
  matrix
    (payoff : Row → Weights Col)
  :
    Game Row Col
  where
    keep        := { payoff h v :=  payoff h v }
    flip        := { payoff v h := -payoff h v }
    zerosum h v := add_neg_cancel ( payoff h v )

end Normal.Game
