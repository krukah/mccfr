import Mccfr.Weights
namespace Normal

/-- A game as one seat sees it: that seat's payoff for each pair of edges. -/
structure
  View
    (Hero : Type*)
    (Vill : Type*)
  where
    payoff : Hero → Weights Vill

end Normal
