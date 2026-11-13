import Mccfr.Policy

namespace Regret

variable {Edge : Type*} [CfrEdge Edge]

/-- How much more `edge` earns than `policy`, against counterfactual values `cfactual`. Rust: `Flow::gain`. -/
def
  gain
    (policy : Policy Edge)
    (cfactual : Edge → ℝ)
    (edge : Edge)
  :
    ℝ
  :=
    cfactual edge - policy.density ⬝ᵥ cfactual

/-- A gain never exceeds the utility `range`. -/
theorem
  gain_abs_le
    (policy : Policy Edge)
    {cfactual : Edge → ℝ}
    {range : ℝ}
    (bounded : ∀ e e', |cfactual e - cfactual e'| ≤ range)
    (edge : Edge)
  :
    |gain policy cfactual edge| ≤ range
  :=
    by
    calc |gain policy cfactual edge|
      _ = |∑ e, policy.density e * (cfactual edge - cfactual e)| := by
        simp [
          gain,
          dotProduct,
          mul_sub,
          Finset.sum_sub_distrib,
          ← Finset.sum_mul,
          policy.unitary]
      _ ≤ ∑ e, |policy.density e * (cfactual edge - cfactual e)| := by
        exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ e, policy.density e * |cfactual edge - cfactual e| := by
        simp [
          abs_mul,
          abs_of_nonneg (policy.semipos _)]
      _ ≤ ∑ e, policy.density e * range := by
        apply Finset.sum_le_sum
        intro other _
        exact mul_le_mul_of_nonneg_left (bounded edge other) (policy.semipos other)
      _ = range := by
        rw [
          ← Finset.sum_mul,
          policy.unitary,
          one_mul]

end Regret
