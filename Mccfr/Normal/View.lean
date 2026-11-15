import Mccfr.Weights
namespace Normal

/-- A game as one seat sees it: that seat's payoff for each pair of edges. -/
structure
  View
    (Row : Type*)
    (Col : Type*)
  where
    payoff : Row → Weights Col

end Normal
