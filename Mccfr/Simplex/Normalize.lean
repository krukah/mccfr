import Mccfr.Simplex
import Mccfr.Measure.Denom
namespace Simplex

variable
  {Edge : Type*}
  [CfrEdge Edge]

/-- A measure scaled to sum to one. -/
noncomputable def
  normalize
    (measure  : Measure Edge)
    (positive : 0 < measure.denom)
  :
    Simplex Edge
  where
    density e := measure.denom⁻¹ * measure.density e
    semipos e :=
      by
      apply mul_nonneg
      · exact inv_nonneg.mpr positive.le
      · exact measure.semipos e
    unitary   :=
      by
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ positive.ne'

/-- Scaling a normalized average back up recovers the weighted sum. -/
theorem
  denom_mul_normalize
    (measure  : Measure Edge)
    (positive : 0 < measure.denom)
    (value    : Weights Edge)
  :
    measure.denom * ((normalize measure positive).density ⬝ᵥ value) = measure.density ⬝ᵥ value
  :=
    by
    simp only [
        normalize,
        dotProduct,
        mul_assoc,
      ← Finset.mul_sum
    ]
    rw [
      ← mul_assoc,
        mul_inv_cancel₀ positive.ne',
        one_mul
    ]

end Simplex
