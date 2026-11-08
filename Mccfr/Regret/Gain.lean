import Mathlib

namespace Regret

variable {Edge : Type*} [Fintype Edge]

/-- How much more `edge` earns than `policy`, against counterfactual values `cfactual`. -/
def gain
    (policy : Edge → ℝ)
    (cfactual : Edge → ℝ)
    (edge : Edge) :
    ℝ :=
  cfactual edge - policy ⬝ᵥ cfactual

/-- A gain never exceeds the utility `range` when `policy` is a distribution. -/
theorem gain_abs_le
    {policy : Edge → ℝ}
    {cfactual : Edge → ℝ}
    {range : ℝ}
    (nonneg : ∀ edge, 0 ≤ policy edge)
    (normalized : ∑ edge, policy edge = 1)
    (bounded : ∀ edge other, |cfactual edge - cfactual other| ≤ range)
    (edge : Edge) :
    |gain policy cfactual edge| ≤ range := by
  calc |gain policy cfactual edge|
    _ = |∑ other, policy other * (cfactual edge - cfactual other)| := by
      simp [
        gain,
        dotProduct,
        mul_sub,
        Finset.sum_sub_distrib,
        ← Finset.sum_mul,
        normalized]
    _ ≤ ∑ other, |policy other * (cfactual edge - cfactual other)| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ other, policy other * |cfactual edge - cfactual other| := by
      simp [
        abs_mul,
        abs_of_nonneg (nonneg _)]
    _ ≤ ∑ other, policy other * range := by
      apply Finset.sum_le_sum
      intro other _
      exact mul_le_mul_of_nonneg_left (bounded edge other) (nonneg other)
    _ = range := by
      rw [
        ← Finset.sum_mul,
        normalized,
        one_mul]

end Regret
