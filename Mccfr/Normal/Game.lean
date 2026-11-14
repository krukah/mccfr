import Mccfr.Utility
namespace Normal

/-- A two-seat zero-sum game: the hero's payoff for each pair of edges. -/
structure
  Game
    (Hero : Type*)
    (Vill : Type*)
  where
    payoff : Hero → Utility Vill

end Normal
