import Mccfr.State.Spec.CfrEdge

namespace Regret

variable {Edge : Type*} [CfrEdge Edge]

/-- Blackwell's potential: squared distance from `regret` to the non-positive orthant. -/
noncomputable def
  potential
    (regret : Edge → ℝ)
  :
    ℝ
  :=
    regret⁺ ⬝ᵥ regret⁺

-- Exercise: unfold to a sum with `simp only [potential, dotProduct]`, then `Finset.sum_nonneg`.
theorem
  potential_nonneg
    (regret : Edge → ℝ)
  :
    0 ≤ potential regret
  :=
    by
    sorry

-- Exercise: unfold as above, then `apply Finset.single_le_sum`. Side goals: `mul_self_nonneg`.
theorem
  posPart_mul_self_le_potential
    (regret : Edge → ℝ)
    (edge : Edge)
  :
    regret⁺ edge * regret⁺ edge ≤ potential regret
  :=
    by
    sorry

private theorem
  posPart_add_mul_self_le
    (accumulated : ℝ)
    (immediate : ℝ)
  :
    (accumulated + immediate)⁺ * (accumulated + immediate)⁺ ≤ (accumulated⁺ + immediate) * (accumulated⁺ + immediate)
  :=
    by
    rcases le_total (accumulated + immediate) 0 with nonpositive | nonneg
    · rw [
        posPart_eq_zero.mpr nonpositive,
        zero_mul]
      exact mul_self_nonneg _
    · rw [posPart_eq_self.mpr nonneg]
      apply mul_self_le_mul_self nonneg
      linarith [le_posPart accumulated]

theorem
  potential_add_le
    (regret : Edge → ℝ)
    (delta : Edge → ℝ)
  :
    potential (regret + delta) ≤ potential regret + 2 * (regret⁺ ⬝ᵥ delta) + delta ⬝ᵥ delta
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
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro edge _
        ring

end Regret
