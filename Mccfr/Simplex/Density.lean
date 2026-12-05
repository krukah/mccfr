import Mccfr.Simplex
namespace Simplex

variable
  {E : Type*}
  [Fintype E]

/-- No edge carries more than all the mass: Mathlib's `weights_apply_le_one`. -/
theorem
  density_le_one
    (policy : Simplex E)
    (edge   : E)
  :
    policy.density edge ≤ 1
  :=
    policy.weights_apply_le_one edge

end Simplex
