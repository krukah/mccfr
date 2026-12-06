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

/-- Flooring regret at zero keeps its potential. -/
theorem
  potential_posPart
    (regret : Weights E)
  :
    potential regret⁺ = potential regret
  :=
    by
    rw [
      potential,
      posPart_eq_self.mpr (posPart_nonneg regret),
      potential
    ]

/-- A regret is at most the root of the potential. -/
theorem
  le_sqrt_potential
    (regret : Weights E)
    (edge   : E)
  :
    regret edge ≤ √(potential regret)
  :=
    (le_posPart _).trans (Real.le_sqrt_of_sq_le ((sq _).trans_le (posPart_mul_self_le_potential regret edge)))

theorem
  posPart_add_mul_self_le
    (accumulated : ℝ)
    (immediate   : ℝ)
  :
    (accumulated + immediate)⁺ * (accumulated + immediate)⁺ ≤
    (accumulated⁺ + immediate) * (accumulated⁺ + immediate)
  :=
    by
    obtain semineg | semipos := le_total (accumulated + immediate) 0
    · rw [
        posPart_eq_zero.mpr semineg,
        zero_mul
      ]
      exact mul_self_nonneg _
    · rw [posPart_eq_self.mpr semipos]
      exact mul_self_le_mul_self semipos (by linarith [le_posPart accumulated])

theorem
  potential_add_le
    (regret : Weights E)
    (delta  : Weights E)
  :
    potential (regret + delta) ≤
    potential regret + 2 * (regret⁺ ⬝ᵥ delta) + delta ⬝ᵥ delta
  :=
    by
    calc potential (regret + delta)
      _ ≤ ∑ e, (regret⁺ e + delta e) * (regret⁺ e + delta e) :=
        Finset.sum_le_sum fun edge _ => posPart_add_mul_self_le (regret edge) (delta edge)
      _ = potential regret + 2 * (regret⁺ ⬝ᵥ delta) + delta ⬝ᵥ delta := by
        simp only [
            potential,
            dotProduct,
            Finset.mul_sum,
          ← Finset.sum_add_distrib
        ]
        exact Finset.sum_congr rfl fun edge _ => by ring

end Regret
