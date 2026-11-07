import Mccfr.Regret.RegretDenom

namespace Regret

variable {A : Type*} [Fintype A]

/-- Regret matching. Uniform when no edge has positive regret. -/
noncomputable def iteratedStrategy (R : A → ℝ) : A → ℝ :=
  if 0 < regretDenom R then (regretDenom R)⁻¹ • R⁺ else fun _ => (Fintype.card A : ℝ)⁻¹

theorem iteratedStrategy_nonneg (R : A → ℝ) (a : A) : 0 ≤ iteratedStrategy R a := by
  unfold iteratedStrategy
  split_ifs with h
  · exact mul_nonneg (inv_nonneg.mpr h.le) (posPart_nonneg R a)
  · positivity

theorem iteratedStrategy_sum [Nonempty A] (R : A → ℝ) : ∑ a, iteratedStrategy R a = 1 := by
  unfold iteratedStrategy
  split_ifs with h
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ h.ne'
  · simp

end Regret
