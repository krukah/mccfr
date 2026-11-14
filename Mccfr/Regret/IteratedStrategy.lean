import Mccfr.Policy.Normalize
import Mccfr.Policy.Uniform
import Mccfr.Regret.RegretDenom
namespace Regret
variable {Edge : Type*} [CfrEdge Edge] [Nonempty Edge]

/-- Regret matching. Rust: `Profile::iterated_strategy`. -/
noncomputable def
  iteratedStrategy
    (regret : Edge → ℝ)
  :
    Policy Edge
  :=
    if positive : 0 < regretDenom regret
    then Policy.normalize { density := regret⁺, semipos := posPart_nonneg regret } positive
    else Policy.uniform

end Regret
