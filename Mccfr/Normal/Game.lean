import Mccfr.Normal.View
namespace Normal

/-- A two-seat zero-sum game: each seat's view, whose payoffs cancel. -/
structure
  Game
    (Hero : Type*)
    (Vill : Type*)
  where
    keep    : View Hero Vill
    flip    : View Vill Hero
    zerosum : ∀ h v, keep.payoff h v + flip.payoff v h = 0

end Normal
