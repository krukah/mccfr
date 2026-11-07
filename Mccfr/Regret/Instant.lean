import Mathlib

namespace Regret

variable {A : Type*} [Fintype A]

/-- How much better each action does than strategy `σ` against utilities `u`. -/
def instant (σ u : A → ℝ) : A → ℝ := fun a => u a - σ ⬝ᵥ u

/-- Instant regret never exceeds the utility range `Δ` when `σ` is a distribution. -/
theorem instant_abs_le {σ u : A → ℝ} {Δ : ℝ} (hσ : ∀ a, 0 ≤ σ a) (hs : ∑ a, σ a = 1)
    (hu : ∀ a b, |u a - u b| ≤ Δ) (a : A) : |instant σ u a| ≤ Δ := by
  calc |instant σ u a|
      = |∑ b, σ b * (u a - u b)| := by
        simp [instant, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs]
    _ ≤ ∑ b, σ b * |u a - u b| := by
        simpa [abs_mul, abs_of_nonneg (hσ _)] using
          Finset.abs_sum_le_sum_abs (fun b => σ b * (u a - u b)) Finset.univ
    _ ≤ ∑ b, σ b * Δ := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hu a b) (hσ b)
    _ = Δ := by rw [← Finset.sum_mul, hs, one_mul]

end Regret
