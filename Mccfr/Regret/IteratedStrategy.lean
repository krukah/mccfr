import Mccfr.Policy.Normalize
import Mccfr.Policy.Uniform
import Mccfr.Regret.Weights
namespace Regret
variable {Edge : Type*} [CfrEdge Edge] [Nonempty Edge]

/-- Regret matching. Rust: `Profile::iterated_strategy`. -/
noncomputable def
  iteratedStrategy
    (regret : Edge → ℝ)
  :
    Policy Edge
  :=
    if positive : 0 < (weights regret).denom
    then Policy.normalize (weights regret) positive
    else Policy.uniform

end Regret
