import Mccfr.Regret.RegretDenom

namespace Regret

variable {Edge : Type*} [Fintype Edge]

/-- Regret matching. Uniform when no edge has positive regret. -/
noncomputable def iteratedStrategy
    (regret : Edge → ℝ) :
    Edge → ℝ :=
  if 0 < regretDenom regret
  then (regretDenom regret)⁻¹ • regret⁺
  else fun _ => (Fintype.card Edge : ℝ)⁻¹

theorem iteratedStrategy_nonneg
    (regret : Edge → ℝ)
    (edge : Edge) :
    0 ≤ iteratedStrategy regret edge := by
  unfold iteratedStrategy
  split_ifs with positive
  · apply mul_nonneg
    · exact inv_nonneg.mpr positive.le
    · exact posPart_nonneg regret edge
  · positivity

theorem iteratedStrategy_sum
    [Nonempty Edge]
    (regret : Edge → ℝ) :
    ∑ edge, iteratedStrategy regret edge = 1 := by
  unfold iteratedStrategy
  split_ifs with positive
  · simp only [
      Pi.smul_apply,
      smul_eq_mul,
      ← Finset.mul_sum]
    exact inv_mul_cancel₀ positive.ne'
  · simp

end Regret
