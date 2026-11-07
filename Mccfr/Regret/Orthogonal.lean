import Mccfr.Regret.Instant
import Mccfr.Regret.Matching

namespace Regret

variable {A : Type*} [Fintype A]

/-- Regret matching leaves no instant regret along the positive-regret direction. -/
theorem matching_orthogonal (R u : A → ℝ) : R⁺ ⬝ᵥ instant (matching R) u = 0 := by
  have split : R⁺ ⬝ᵥ instant (matching R) u = R⁺ ⬝ᵥ u - (∑ a, R⁺ a) * (matching R ⬝ᵥ u) := by
    simp [instant, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [split, matching]
  split_ifs with h
  · rw [smul_dotProduct, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul, sub_self]
  · have zero : R⁺ = 0 := funext fun a => le_antisymm
      ((Finset.single_le_sum (fun b _ => posPart_nonneg R b) (Finset.mem_univ a)).trans
        (not_lt.mp h))
      (posPart_nonneg R a)
    rw [zero]
    simp

end Regret
