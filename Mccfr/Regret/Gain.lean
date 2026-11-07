import Mathlib

namespace Regret

variable {A : Type*} [Fintype A]

/-- How much more edge `a` earns than strategy `σ`, against counterfactual values `u`. -/
def gain (σ u : A → ℝ) (a : A) : ℝ := u a - σ ⬝ᵥ u

/-- A gain never exceeds the utility range `Δ` when `σ` is a distribution. -/
theorem gain_abs_le {σ u : A → ℝ} {Δ : ℝ} (hσ : ∀ a, 0 ≤ σ a) (hs : ∑ a, σ a = 1)
    (hu : ∀ a b, |u a - u b| ≤ Δ) (a : A) : |gain σ u a| ≤ Δ := by
  calc |gain σ u a|
      = |∑ b, σ b * (u a - u b)| := by
        simp [gain, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs]
    _ ≤ ∑ b, σ b * |u a - u b| := by
        simpa [abs_mul, abs_of_nonneg (hσ _)] using
          Finset.abs_sum_le_sum_abs (fun b => σ b * (u a - u b)) Finset.univ
    _ ≤ ∑ b, σ b * Δ := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hu a b) (hσ b)
    _ = Δ := by rw [← Finset.sum_mul, hs, one_mul]

end Regret
