import Mccfr.Simplex
namespace Simplex

variable
  {Edge : Type*}
  [Fintype Edge]

/-- No edge carries more than all the mass: Mathlib's `weights_apply_le_one`. -/
theorem
  density_le_one
    (policy : Simplex Edge)
    (edge   : Edge)
  :
    policy.density edge ≤ 1
  :=
    policy.weights_apply_le_one edge

end Simplex
