import Mccfr.Simplex
import Mccfr.Weights.Denom
namespace Simplex
variable {Edge : Type*} [CfrEdge Edge]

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
    unitary :=
      by
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ positive.ne'

end Simplex
