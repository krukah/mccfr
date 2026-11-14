import Mccfr.Weights
namespace Normal

/-- A two-seat zero-sum game, stored as the first seat's payoff. Read it through `keep` or `flip`. -/
structure
  Game
    (Hero : Type*)
    (Vill : Type*)
  where
    payoff : Hero → Weights Vill

end Normal
