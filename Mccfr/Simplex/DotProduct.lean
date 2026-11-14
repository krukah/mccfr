import Mccfr.Simplex
namespace Simplex

variable
  {Edge : Type*}
  [CfrEdge Edge]

/-- Averaging under a policy never exceeds a bound on every edge. -/
theorem
  dotProduct_le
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
        exact mul_le_mul_of_nonneg_left (bounded edge) (policy.semipos edge)
      _ = bound := by
        rw [
          ← Finset.sum_mul,
            policy.unitary,
            one_mul
        ]

/-- Averaging under a policy never falls below a bound on every edge. -/
theorem
  le_dotProduct
    (policy  : Simplex Edge)
    {value   : Weights Edge}
    {bound   : ℝ}
    (bounded : ∀ e, bound ≤ value e)
  :
    bound ≤ policy.density ⬝ᵥ value
  :=
    by
    have negated := policy.dotProduct_le (value := -value) fun e => neg_le_neg (bounded e)
    rw [dotProduct_neg] at negated
    linarith

theorem
  abs_dotProduct_le
    (policy  : Simplex Edge)
    {value   : Weights Edge}
    {bound   : ℝ}
    (bounded : ∀ e, |value e| ≤ bound)
  :
    |policy.density ⬝ᵥ value| ≤ bound
  :=
    by
    have lower := policy.le_dotProduct fun e => (abs_le.mp (bounded e)).1
    have upper := policy.dotProduct_le fun e => (abs_le.mp (bounded e)).2
    exact abs_le.mpr ⟨lower, upper⟩

/-- A policy averages a constant to itself. -/
theorem
  dotProduct_const
    (policy   : Simplex Edge)
    (constant : ℝ)
  :
    policy.density ⬝ᵥ (fun _ => constant) = constant
  :=
    by
    simp only [
        dotProduct,
      ← Finset.sum_mul,
        policy.unitary,
        one_mul
    ]

end Simplex
