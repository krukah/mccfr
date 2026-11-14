import Mccfr.Simplex.Normalize
import Mccfr.Simplex.Uniform
import Mccfr.Regret.Measure
namespace Regret

variable
  {Edge : Type*}
  [CfrEdge Edge]
  [Nonempty Edge]

/-- Regret matching. Rust: `Profile::iterated_strategy`. -/
noncomputable def
  iteratedStrategy
    (regret : Weights Edge)
  :
    Simplex Edge
  :=
    if positive : 0 < (measure regret).denom
    then Simplex.normalize (measure regret) positive
    else Simplex.uniform

end Regret
