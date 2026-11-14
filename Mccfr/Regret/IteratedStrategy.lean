import Mccfr.Simplex.Normalize
import Mccfr.Simplex.Uniform
import Mccfr.Regret.Weights
namespace Regret

variable
  {Edge : Type*}
  [CfrEdge Edge]
  [Nonempty Edge]

/-- Regret matching. Rust: `Profile::iterated_strategy`. -/
noncomputable def
  iteratedStrategy
    (regret : Utility Edge)
  :
    Simplex Edge
  :=
    if positive : 0 < (weights regret).denom
    then Simplex.normalize (weights regret) positive
    else Simplex.uniform

end Regret
