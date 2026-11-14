import Mccfr.Simplex
import Mccfr.Utility
import Mccfr.Weights.Denom
namespace Simplex

variable
  {Edge : Type*}
  [CfrEdge Edge]

/-- Weights scaled to sum to one. -/
noncomputable def
  normalize
    (weights : Weights Edge)
    (positive : 0 < weights.denom)
  :
    Simplex Edge
  where
    density e := weights.denom⁻¹ * weights.density e
    semipos e :=
      by
      apply mul_nonneg
      · exact inv_nonneg.mpr positive.le
      · exact weights.semipos e
    unitary   :=
      by
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ positive.ne'

/-- Scaling a normalized average back up recovers the weighted sum. -/
theorem
  denom_mul_normalize
    (weights : Weights Edge)
    (positive : 0 < weights.denom)
    (value : Utility Edge)
  :
    weights.denom * ((normalize weights positive).density ⬝ᵥ value) = weights.density ⬝ᵥ value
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
