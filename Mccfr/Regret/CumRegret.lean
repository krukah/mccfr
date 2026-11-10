import Mccfr.Regret.Gain
import Mccfr.Regret.IteratedStrategy

namespace Regret

variable {Edge : Type*} [Fintype Edge] [Nonempty Edge]

/-- Cumulative regret after `epoch` rounds of regret matching against counterfactual values `cfactual`. -/
noncomputable def cumRegret
    (cfactual : ℕ → Edge → ℝ) :
    ℕ → Edge → ℝ
  | 0 =>
    0
  | epoch + 1 =>
    let regret := cumRegret cfactual epoch
    regret + gain (iteratedStrategy regret) (cfactual epoch)

end Regret
