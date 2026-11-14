import Mccfr.Policy
namespace Policy
variable {Edge : Type*} [CfrEdge Edge]

/-- Weights scaled to sum to one. -/
noncomputable def
  normalize
    (weights : Weights Edge)
    (positive : 0 < ∑ e, weights.density e)
  :
    Policy Edge
  where
    density := (∑ e, weights.density e)⁻¹ • weights.density
    semipos e :=
      by
      apply mul_nonneg
      · exact inv_nonneg.mpr positive.le
      · exact weights.semipos e
    unitary :=
      by
      simp only [
          Pi.smul_apply,
          smul_eq_mul,
        ← Finset.mul_sum
      ]
      exact inv_mul_cancel₀ positive.ne'

end Policy
