import Mccfr.Simplex
namespace Simplex

variable
  {Edge : Type*}
  [Fintype Edge]

/-- Averaging under a policy never exceeds a bound on every edge. -/
theorem
  dotProduct_le_of_forall_le
    (policy  : Simplex Edge)
    {value   : Weights Edge}
    {bound   : ℝ}
    (bounded : ∀ e, value e ≤ bound)
  :
    policy.density ⬝ᵥ value ≤ bound
  :=
    by
    calc policy.density ⬝ᵥ value
      _ ≤ ∑ e, policy.density e * bound := by
        apply Finset.sum_le_sum
        intro edge _
        exact mul_le_mul_of_nonneg_left (bounded edge) (policy.density_nonneg edge)
      _ = bound := by
        rw [
          ← Finset.sum_mul,
            policy.sum_density,
            one_mul
        ]

/-- Averaging under a policy never falls below a bound on every edge. -/
theorem
  le_dotProduct_of_forall_le
    (policy  : Simplex Edge)
    {value   : Weights Edge}
    {bound   : ℝ}
    (bounded : ∀ e, bound ≤ value e)
  :
    bound ≤ policy.density ⬝ᵥ value
  :=
    by
    have negated := policy.dotProduct_le_of_forall_le (value := -value) fun e => neg_le_neg (bounded e)
    rw [dotProduct_neg] at negated
    linarith

theorem
  abs_dotProduct_le_of_forall_abs_le
    (policy  : Simplex Edge)
    {value   : Weights Edge}
    {bound   : ℝ}
    (bounded : ∀ e, |value e| ≤ bound)
  :
    |policy.density ⬝ᵥ value| ≤ bound
  :=
    by
    have lower := policy.le_dotProduct_of_forall_le fun e => (abs_le.mp (bounded e)).1
    have upper := policy.dotProduct_le_of_forall_le fun e => (abs_le.mp (bounded e)).2
    exact abs_le.mpr ⟨lower, upper⟩

end Simplex
