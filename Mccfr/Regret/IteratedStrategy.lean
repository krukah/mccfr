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

/-- Scaling regret matching by total positive regret recovers the positive-regret sum. -/
theorem
  denom_mul_iteratedStrategy
    (value  : Weights Edge)
    (regret : Weights Edge)
  :
    (measure regret).denom * ((iteratedStrategy regret).density ⬝ᵥ value) = (measure regret).density ⬝ᵥ value
  :=
    by
    unfold iteratedStrategy
    split_ifs with positive
    · exact Simplex.denom_mul_normalize value (measure regret) positive
    · simp [Measure.denom, (measure regret).density_eq_zero positive]

end Regret
