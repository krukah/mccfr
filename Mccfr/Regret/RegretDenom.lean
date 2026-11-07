import Mathlib

namespace Regret

variable {A : Type*} [Fintype A]

/-- Normalizer for regret matching: total positive regret. -/
noncomputable def regretDenom (R : A → ℝ) : ℝ := ∑ a, R⁺ a

theorem regretDenom_nonneg (R : A → ℝ) : 0 ≤ regretDenom R :=
  Finset.sum_nonneg fun a _ => posPart_nonneg R a

theorem posPart_eq_zero_of_regretDenom (R : A → ℝ) (h : ¬0 < regretDenom R) : R⁺ = 0 :=
  funext fun a => le_antisymm
    ((Finset.single_le_sum (fun b _ => posPart_nonneg R b) (Finset.mem_univ a)).trans
      (not_lt.mp h))
    (posPart_nonneg R a)

end Regret
