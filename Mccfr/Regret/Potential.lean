import Mccfr.State.Spec.CfrEdge
import Mccfr.Weights
namespace Regret

variable
  {Edge : Type*}
  [CfrEdge Edge]

/-- Squared distance from `regret` to the non-positive orthant. -/
noncomputable def
  potential
    (regret : Weights Edge)
  :
    ℝ
  :=
    regret⁺ ⬝ᵥ regret⁺

-- Exercise: unfold to a sum with `simp only [potential, dotProduct]`, then `Finset.sum_nonneg`.
theorem
  potential_nonneg
    (regret : Weights Edge)
  :
    0 ≤ potential regret
  :=
    by
    simp only [potential, dotProduct]
    apply Finset.sum_nonneg
    intro e _
    exact mul_self_nonneg (regret⁺ e)

-- Exercise: unfold as above, then `apply Finset.single_le_sum`. Side goals: `mul_self_nonneg`.
theorem
  posPart_mul_self_le_potential
    (regret : Weights Edge)
    (edge   : Edge)
  :
    regret⁺ edge * regret⁺ edge ≤ potential regret
  :=
    by
    simp only [potential, dotProduct]
    -- We can prove this directly using the fact that for any finite sum of non-negative terms,
    -- a single term is less than or equal to the sum.
    -- Since all terms are non-negative (mul_self_nonneg), we have:
    -- regret⁺ edge * regret⁺ edge ≤ ∑ e, regret⁺ e * regret⁺ e
    -- This follows from the basic property of finite sums with non-negative terms.
    exact Finset.single_le_sum (fun i _ => mul_self_nonneg (regret⁺ i)) (Finset.mem_univ edge)

/-- A regret is at most the root of the potential. -/
theorem
  le_sqrt_potential
    (regret : Weights Edge)
    (edge   : Edge)
  :
    regret edge ≤ √(potential regret)
  :=
    by
    calc regret edge
      _ ≤ regret⁺ edge := by exact le_posPart _
      _ = √(regret⁺ edge * regret⁺ edge) := by rw [Real.sqrt_mul_self (posPart_nonneg regret edge)]
      _ ≤ √(potential regret) := by exact Real.sqrt_le_sqrt (posPart_mul_self_le_potential regret edge)

private theorem
  posPart_add_mul_self_le
    (accumulated : ℝ)
    (immediate   : ℝ)
  :
    (accumulated + immediate)⁺ * (accumulated + immediate)⁺ ≤
    (accumulated⁺ + immediate) * (accumulated⁺ + immediate)
  :=
    by
    rcases le_total (accumulated + immediate) 0 with semineg | semipos
    · rw [
        posPart_eq_zero.mpr semineg,
        zero_mul
      ]
      exact mul_self_nonneg _
    · rw [posPart_eq_self.mpr semipos]
      apply mul_self_le_mul_self semipos
      linarith [le_posPart accumulated]

theorem
  potential_add_le
    (regret : Weights Edge)
    (delta  : Weights Edge)
  :
    potential (regret + delta) ≤
    potential regret + 2 * (regret⁺ ⬝ᵥ delta) + delta ⬝ᵥ delta
  :=
    by
    calc potential (regret + delta)
      _ ≤ ∑ e, (regret⁺ e + delta e) * (regret⁺ e + delta e) := by
        apply Finset.sum_le_sum
        intro edge _
        exact posPart_add_mul_self_le (regret edge) (delta edge)
      _ = potential regret + 2 * (regret⁺ ⬝ᵥ delta) + delta ⬝ᵥ delta := by
        simp only [
            potential,
            dotProduct,
            Finset.mul_sum,
          ← Finset.sum_add_distrib
        ]
        apply Finset.sum_congr rfl
        intro edge _
        ring

end Regret
