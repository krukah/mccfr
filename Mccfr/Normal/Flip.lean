import Mathlib

namespace Normal

/-- The same game, seen from the vill's seat. -/
def
  flip
    {Hero Vill : Type*}
    (payoff : Hero → Vill → ℝ)
  :
    Vill → Hero → ℝ
  :=
    fun v h => -payoff h v

end Normal
