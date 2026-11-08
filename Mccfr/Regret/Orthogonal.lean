import Mccfr.Regret.Gain
import Mccfr.Regret.IteratedStrategy

namespace Regret

variable {Edge : Type*} [Fintype Edge]

/-- Regret matching earns no gain along the positive-regret direction. -/
theorem iteratedStrategy_orthogonal
    (regret : Edge → ℝ)
    (cfactual : Edge → ℝ) :
    regret⁺ ⬝ᵥ gain (iteratedStrategy regret) cfactual = 0 := by
  calc regret⁺ ⬝ᵥ gain (iteratedStrategy regret) cfactual
    _ = regret⁺ ⬝ᵥ cfactual - regretDenom regret * (iteratedStrategy regret ⬝ᵥ cfactual) := by
      simp [
        gain,
        regretDenom,
        dotProduct,
        mul_sub,
        Finset.sum_sub_distrib,
        Finset.sum_mul]
    _ = 0 := by
      unfold iteratedStrategy
      split_ifs with positive
      · rw [
          smul_dotProduct,
          smul_eq_mul,
          ← mul_assoc,
          mul_inv_cancel₀ positive.ne',
          one_mul,
          sub_self]
      · rw [
          posPart_eq_zero_of_regretDenom regret positive,
          le_antisymm (not_lt.mp positive) (regretDenom_nonneg regret)]
        simp

end Regret
