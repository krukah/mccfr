import Mccfr.Regret.Gain
import Mccfr.Regret.IteratedStrategy
namespace Regret
variable {Edge : Type*} [CfrEdge Edge] [Nonempty Edge]

/-- Regret matching gains nothing along positive regret. -/
theorem
  iteratedStrategy_orthogonal
    (regret : Edge → ℝ)
    (cfactual : Edge → ℝ)
  :
    regret⁺ ⬝ᵥ gain (iteratedStrategy regret) cfactual = 0
  :=
    by
    calc regret⁺ ⬝ᵥ gain (iteratedStrategy regret) cfactual
      _ = (weights regret).density ⬝ᵥ cfactual
          - (weights regret).denom * ((iteratedStrategy regret).density ⬝ᵥ cfactual) := by
        simp [
          gain,
          weights,
          Weights.denom,
          dotProduct,
          mul_sub,
          Finset.sum_sub_distrib,
          Finset.sum_mul
        ]
      _ = 0 := by
        unfold iteratedStrategy
        split_ifs with positive
        · simp only [
            Simplex.normalize,
            dotProduct,
            mul_assoc,
            ← Finset.mul_sum
          ]
          rw [
            ← mul_assoc,
              mul_inv_cancel₀ positive.ne',
              one_mul,
              sub_self
          ]
        · rw [
            Weights.density_eq_zero_of_denom (weights regret) positive,
            le_antisymm (not_lt.mp positive) (Weights.denom_nonneg (weights regret))
          ]
          simp

end Regret
