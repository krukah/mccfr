import Mathlib
import Mccfr.Weights
namespace Regret

variable
  {E : Type*}
  [Fintype E]

/-- Squared distance from `regret` to the non-positive orthant. -/
noncomputable def
  potential
    (regret : Weights E)
  :
    ℝ
  :=
    regret⁺ ⬝ᵥ regret⁺

-- Exercise: unfold to a sum with `simp only [potential, dotProduct]`, then `Finset.sum_nonneg`.
theorem
  potential_nonneg
    (regret : Weights E)
  :
    0 ≤ potential regret
  :=
    by
    simp only [
      potential,
      dotProduct
    ]
    exact Finset.sum_nonneg fun e _ => mul_self_nonneg _

-- Exercise: unfold as above, then `apply Finset.single_le_sum`. Side goals: `mul_self_nonneg`.
theorem
  posPart_mul_self_le_potential
    (regret : Weights E)
    (edge   : E)
  :
    regret⁺ edge * regret⁺ edge ≤ potential regret
  :=
    by
    simp only [
      potential,
      dotProduct
    ]
    exact Finset.single_le_sum (fun e _ => mul_self_nonneg _) (Finset.mem_univ edge)

/-- A regret is at most the root of the potential. -/
theorem
  le_sqrt_potential
    (regret : Weights E)
    (edge   : E)
  :
    regret edge ≤ √(potential regret)
  :=
    (le_posPart _).trans (Real.le_sqrt_of_sq_le ((sq _).trans_le (posPart_mul_self_le_potential regret edge)))

end Regret
