import Mccfr.Normal.Game
namespace Normal.Game

variable
  {Hero : Type*}
  {Vill : Type*}

/-- The zero-sum game of a payoff matrix: the vill pays what the hero wins. -/
def
  matrix
    (payoff : Hero → Weights Vill)
  :
    Game Hero Vill
  where
    keep        := { payoff h v :=  payoff h v }
    flip        := { payoff v h := -payoff h v }
    zerosum h v := add_neg_cancel ( payoff h v )

end Normal.Game
