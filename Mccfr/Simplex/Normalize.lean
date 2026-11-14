import Mccfr.Simplex
import Mccfr.Nonzero.Denom
namespace Simplex

variable
  {Edge : Type*}
  [CfrEdge Edge]

/-- A nonzero measure scaled to sum to one. -/
noncomputable def
  normalize
    (measure : Nonzero Edge)
  :
    Simplex Edge
  where
    density e := measure.denom⁻¹ * measure.density e
    semipos e :=
      by
      apply mul_nonneg
      · exact inv_nonneg.mpr measure.denom_pos.le
      · exact measure.semipos e
    unitary   :=
      by
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ measure.denom_pos.ne'

/-- Scaling a normalized average back up recovers the weighted sum. -/
theorem
  denom_mul_normalize
    (value   : Weights Edge)
    (measure : Nonzero Edge)
  :
    measure.denom * ((normalize measure).density ⬝ᵥ value) = measure.density ⬝ᵥ value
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
        mul_inv_cancel₀ measure.denom_pos.ne',
        one_mul
    ]

end Simplex
