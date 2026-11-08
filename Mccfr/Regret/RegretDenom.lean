import Mathlib

namespace Regret

variable {Edge : Type*} [Fintype Edge]

/-- Normalizer for regret matching: total positive regret. -/
noncomputable def regretDenom
    (regret : Edge → ℝ) :
    ℝ :=
  ∑ edge, regret⁺ edge

theorem regretDenom_nonneg
    (regret : Edge → ℝ) :
    0 ≤ regretDenom regret := by
  apply Finset.sum_nonneg
  intro edge _
  exact posPart_nonneg regret edge

theorem posPart_eq_zero_of_regretDenom
    (regret : Edge → ℝ)
    (nonpositive : ¬0 < regretDenom regret) :
    regret⁺ = 0 := by
  funext edge
  apply le_antisymm
  · calc regret⁺ edge
      _ ≤ regretDenom regret := by
        apply Finset.single_le_sum (fun other _ => posPart_nonneg regret other)
        exact Finset.mem_univ edge
      _ ≤ 0 := by
        exact not_lt.mp nonpositive
  · exact posPart_nonneg regret edge

end Regret
