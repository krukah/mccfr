import Mathlib

namespace Regret

variable {A : Type*} [Fintype A]

/-- Blackwell's potential: squared distance from `R` to the non-positive orthant. -/
noncomputable def potential (R : A → ℝ) : ℝ := R⁺ ⬝ᵥ R⁺

-- Exercise: unfold to a sum with `simp only [potential, dotProduct]`, then `Finset.sum_nonneg`.
theorem potential_nonneg (R : A → ℝ) : 0 ≤ potential R := by
  sorry

-- Exercise: unfold as above, then `apply Finset.single_le_sum`. Side goals: `mul_self_nonneg`.
theorem posPart_mul_self_le_potential (R : A → ℝ) (a : A) : R⁺ a * R⁺ a ≤ potential R := by
  sorry

private theorem posPart_add_mul_self_le (x y : ℝ) :
    (x + y)⁺ * (x + y)⁺ ≤ (x⁺ + y) * (x⁺ + y) := by
  rcases le_total (x + y) 0 with h | h
  · simp [posPart_eq_zero.mpr h, mul_self_nonneg]
  · rw [posPart_eq_self.mpr h]
    exact mul_self_le_mul_self h (by linarith [le_posPart x])

theorem potential_add_le (R r : A → ℝ) :
    potential (R + r) ≤ potential R + 2 * (R⁺ ⬝ᵥ r) + r ⬝ᵥ r := by
  calc potential (R + r)
      ≤ ∑ a, (R⁺ a + r a) * (R⁺ a + r a) :=
        Finset.sum_le_sum fun a _ => posPart_add_mul_self_le (R a) (r a)
    _ = potential R + 2 * (R⁺ ⬝ᵥ r) + r ⬝ᵥ r := by
        simp only [potential, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring

end Regret
