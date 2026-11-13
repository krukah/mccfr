import Mathlib

namespace Normal

/-- The same zero-sum game, seen from the villain's seat. -/
def
  flip
    {Hero Vill : Type*}
    (payoff : Hero → Vill → ℝ)
  :
    Vill → Hero → ℝ
  :=
    fun v h => -payoff h v

end Normal
