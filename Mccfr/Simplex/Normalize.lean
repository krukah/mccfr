import Mccfr.Nonzero.Denom
import Mccfr.Simplex
namespace Simplex

variable
  {Edge : Type*}
  [CfrEdge Edge]

/-- A nonzero measure scaled to sum to one. -/
noncomputable def
  normalize
    (nonzero : Nonzero Edge)
  :
    Simplex Edge
  :=
    .mk
      (fun e => nonzero.denom⁻¹ * nonzero.density e)
      (fun e =>
        by
        apply mul_nonneg
        · exact inv_nonneg.mpr nonzero.denom_pos.le
        · exact nonzero.semipos e)
      (by
        rw [← Finset.mul_sum]
        exact inv_mul_cancel₀ nonzero.denom_pos.ne')

/-- Scaling a normalized average back up recovers the weighted sum. -/
theorem
  denom_mul_normalize
    (value   : Weights Edge)
    (nonzero : Nonzero Edge)
  :
    nonzero.denom * ((normalize nonzero).density ⬝ᵥ value) =
    nonzero.density ⬝ᵥ value
  :=
    by
    simp only [
        normalize,
        density_mk,
        dotProduct,
        mul_assoc,
      ← Finset.mul_sum
    ]
    rw [
      ← mul_assoc,
        mul_inv_cancel₀ nonzero.denom_pos.ne',
        one_mul
    ]

end Simplex
