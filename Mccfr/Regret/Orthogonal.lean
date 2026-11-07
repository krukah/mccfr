import Mccfr.Regret.Gain
import Mccfr.Regret.IteratedStrategy

namespace Regret

variable {A : Type*} [Fintype A]

/-- Regret matching earns no gain along the positive-regret direction. -/
theorem iteratedStrategy_orthogonal (R u : A → ℝ) : R⁺ ⬝ᵥ gain (iteratedStrategy R) u = 0 := by
  have split : R⁺ ⬝ᵥ gain (iteratedStrategy R) u
      = R⁺ ⬝ᵥ u - regretDenom R * (iteratedStrategy R ⬝ᵥ u) := by
    simp [gain, regretDenom, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [split, iteratedStrategy]
  split_ifs with h
  · rw [smul_dotProduct, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul, sub_self]
  · rw [posPart_eq_zero_of_regretDenom R h, le_antisymm (not_lt.mp h) (regretDenom_nonneg R)]
    simp

end Regret
