import Mccfr.Normal.View
namespace Normal

/-- A two-seat zero-sum game: each seat's view, whose payoffs cancel. -/
structure
  Game
    (Row : Type*)
    (Col : Type*)
  where
    keep    : View Row Col
    flip    : View Col Row
    zerosum : ∀ h v, keep.payoff h v + flip.payoff v h = 0

end Normal
