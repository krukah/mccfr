import Mccfr.Simplex
import Mccfr.Utility
namespace Simplex

variable
  {Edge : Type*}
  [CfrEdge Edge]

/-- Averaging under a policy never exceeds a bound on every edge. -/
theorem
  dotProduct_le
    (policy : Simplex Edge)
    {value : Utility Edge}
    {bound : ℝ}
    (bounded : ∀ e, value e ≤ bound)
  :
    policy.density ⬝ᵥ value ≤ bound
  :=
    by
    calc policy.density ⬝ᵥ value
      _ ≤ ∑ e, policy.density e * bound := by
        apply Finset.sum_le_sum
        intro edge _
        exact mul_le_mul_of_nonneg_left (bounded edge) (policy.semipos edge)
      _ = bound := by
        rw [
          ← Finset.sum_mul,
            policy.unitary,
            one_mul
        ]

theorem
  abs_dotProduct_le
    (policy : Simplex Edge)
    {value : Utility Edge}
    {bound : ℝ}
    (bounded : ∀ e, |value e| ≤ bound)
  :
    |policy.density ⬝ᵥ value| ≤ bound
  :=
    by
    have upper := policy.dotProduct_le fun e => (abs_le.mp (bounded e)).2
    have lower := policy.dotProduct_le (value := -value) fun e => neg_le.mp (abs_le.mp (bounded e)).1
    rw [dotProduct_neg] at lower
    exact abs_le.mpr ⟨by linarith, upper⟩

/-- A policy averages a constant to itself. -/
theorem
  dotProduct_const
    (policy : Simplex Edge)
    (value : ℝ)
  :
    policy.density ⬝ᵥ (fun _ => value) = value
  :=
    by
    simp only [
        dotProduct,
      ← Finset.sum_mul,
        policy.unitary,
        one_mul
    ]

end Simplex
