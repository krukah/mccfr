import Mccfr.Simplex
namespace Simplex

variable
  {E : Type*}

/-- No edge carries more than all the mass: Mathlib's `weights_apply_le_one`. -/
theorem
  density_le_one
    (policy : Simplex E)
    (edge   : E)
  :
    policy.density edge ≤ 1
  :=
    policy.weights_apply_le_one edge

/-- Children whose masses split a parent's by a policy sum to at most the parent's. -/
theorem
  sum_le_of_forall_le_mul_density
    [Fintype E]
    (policy  : Simplex E)
    (masses  : Weights E)
    (other   : ℝ)
    (each    : ∀ i, masses i ≤ other * policy.density i)
  :
    ∑ i, masses i ≤ other
  :=
    by
    calc ∑ i, masses i
      _ ≤ ∑ i, other * policy.density i := Finset.sum_le_sum fun i _ => each i
      _ = other := by rw [← Finset.mul_sum, policy.sum_density, mul_one]

end Simplex
