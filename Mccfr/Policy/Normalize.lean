import Mccfr.Policy

namespace Policy
variable {Edge : Type*} [CfrEdge Edge]

/-- Weights scaled to sum to one. -/
noncomputable def
  normalize
    (weight : Edge → ℝ)
    (semipos : 0 ≤ weight)
    (positive : 0 < ∑ e, weight e)
  :
    Policy Edge
  where
    density := (∑ e, weight e)⁻¹ • weight
    semipos e :=
      by
      apply mul_nonneg
      · exact inv_nonneg.mpr positive.le
      · exact semipos e
    unitary :=
      by
      simp only [
          Pi.smul_apply,
          smul_eq_mul,
        ← Finset.mul_sum
      ]
      exact inv_mul_cancel₀ positive.ne'

end Policy
