import Mccfr.Simplex
namespace Simplex

variable
  {E : Type*}

/-- A simplex is its probabilities. -/
theorem
  eq_of_density_eq
    {simplex : Simplex E}
    {other   : Simplex E}
    (same    : simplex.density = other.density)
  :
    simplex = other
  :=
    Convexity.StdSimplex.ext (DFunLike.ext _ _ (congrFun same))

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
    (total   : ℝ)
    (each    : ∀ i, masses i ≤ total * policy.density i)
  :
    ∑ i, masses i ≤ total
  :=
    by
    calc ∑ i, masses i
      _ ≤ ∑ i, total * policy.density i := Finset.sum_le_sum fun i _ => each i
      _ = total := by rw [← Finset.mul_sum, policy.sum_density, mul_one]

end Simplex
