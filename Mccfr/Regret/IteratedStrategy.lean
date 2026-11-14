import Mccfr.Regret.Measure
import Mccfr.Simplex.Normalize
import Mccfr.Simplex.Uniform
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
    if nonzero : (measure regret).density ≠ 0
    then Simplex.normalize { measure regret with nonzero }
    else Simplex.uniform

/-- Scaling regret matching by total positive regret recovers the positive-regret sum. -/
theorem
  denom_mul_iteratedStrategy
    (value  : Weights Edge)
    (regret : Weights Edge)
  :
    (measure regret).denom * ((iteratedStrategy regret).density ⬝ᵥ value) =
    (measure regret).density ⬝ᵥ value
  :=
    by
    unfold iteratedStrategy
    split_ifs with nonzero
    · exact Simplex.denom_mul_normalize value { measure regret with nonzero }
    · simp [Measure.denom, not_not.mp nonzero]

end Regret
