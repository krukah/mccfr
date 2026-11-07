import Mathlib

/-! Regret matching: play each action in proportion to its positive regret. -/

namespace Regret

variable {A : Type*} [Fintype A]

/-- Uniform when no action has positive regret. -/
noncomputable def matching (R : A → ℝ) : A → ℝ :=
  if 0 < ∑ a, R⁺ a then (∑ a, R⁺ a)⁻¹ • R⁺ else fun _ => (Fintype.card A : ℝ)⁻¹

theorem matching_nonneg (R : A → ℝ) (a : A) : 0 ≤ matching R a := by
  unfold matching
  split_ifs with h
  · exact mul_nonneg (inv_nonneg.mpr h.le) (posPart_nonneg _)
  · positivity

theorem matching_sum [Nonempty A] (R : A → ℝ) : ∑ a, matching R a = 1 := by
  unfold matching
  split_ifs with h
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ h.ne']
  · simp

end Regret
