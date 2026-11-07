import Mccfr.Regret.Instant
import Mccfr.Regret.Matching

namespace Regret

variable {A : Type*} [Fintype A]

/-- Cumulative regret after `t` rounds of regret matching against utilities `u`. -/
noncomputable def cumulative (u : ℕ → A → ℝ) : ℕ → A → ℝ
  | 0 => 0
  | t + 1 => cumulative u t + instant (matching (cumulative u t)) (u t)

end Regret
