import Mccfr.Policy.Normalize
import Mccfr.Policy.Uniform
import Mccfr.Regret.RegretDenom

namespace Regret

variable {Edge : Type*} [Fintype Edge] [Nonempty Edge]

/-- Regret matching. -/
noncomputable def iteratedStrategy
    (regret : Edge → ℝ) :
    Policy Edge :=
  if positive : 0 < regretDenom regret
  then Policy.normalize regret⁺ (posPart_nonneg regret) positive
  else Policy.uniform

end Regret
