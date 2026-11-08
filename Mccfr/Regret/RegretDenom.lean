import Mathlib

namespace Regret

variable {Edge : Type*} [Fintype Edge]

/-- Normalizer for regret matching: total positive regret. -/
noncomputable def regretDenom (regret : Edge → ℝ) : ℝ := ∑ edge, regret⁺ edge

theorem regretDenom_nonneg (regret : Edge → ℝ) : 0 ≤ regretDenom regret :=
  Finset.sum_nonneg fun edge _ => posPart_nonneg regret edge

theorem posPart_eq_zero_of_regretDenom (regret : Edge → ℝ) (nonpositive : ¬0 < regretDenom regret) :
    regret⁺ = 0 :=
  funext fun edge => le_antisymm
    ((Finset.single_le_sum (fun other _ => posPart_nonneg regret other) (Finset.mem_univ edge)).trans
      (not_lt.mp nonpositive))
    (posPart_nonneg regret edge)

end Regret
