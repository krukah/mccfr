import Mathlib

namespace Normal

/-- The same zero-sum game, seen from the villain's seat. -/
def
  flip
    {Hero Villain : Type*}
    (payoff : Hero → Villain → ℝ)
  :
    Villain → Hero → ℝ
  :=
    fun v h => -payoff h v

end Normal
