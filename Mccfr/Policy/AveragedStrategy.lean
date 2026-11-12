import Mccfr.Policy

namespace Policy

variable {Edge : Type*} [CfrEdge Edge]

/-- The mean of the first `epochs` policies. Rust: `Profile::averaged_strategy`, constant weights. -/
noncomputable def
  averagedStrategy
    (policies : ℕ → Policy Edge)
    (epochs : ℕ)
    (positive : 0 < epochs)
  :
    Policy Edge
  where
    density e := (epochs : ℝ)⁻¹ * ∑ t ∈ Finset.range epochs, policies t e
    nonneg e :=
      by
      apply mul_nonneg
      · positivity
      · exact Finset.sum_nonneg fun t _ => (policies t).nonneg e
    normalized :=
      by
      rw [
        ← Finset.mul_sum,
        Finset.sum_comm]
      simp only [
        Policy.normalized,
        Finset.sum_const,
        Finset.card_range,
        nsmul_eq_mul,
        mul_one]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr positive.ne')

end Policy
