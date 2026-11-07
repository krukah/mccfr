import Mccfr.Regret.Gain
import Mccfr.Regret.IteratedStrategy

namespace Regret

variable {A : Type*} [Fintype A]

/-- Cumulative regret after `t` epochs of regret matching against counterfactual values `u`. -/
noncomputable def cumRegret (u : ℕ → A → ℝ) : ℕ → A → ℝ
  | 0 => 0
  | t + 1 => cumRegret u t + gain (iteratedStrategy (cumRegret u t)) (u t)

end Regret
