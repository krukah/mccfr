import Mccfr.Simplex
namespace Simplex

variable
  {Edge : Type*}
  [Fintype Edge]

/-- Positive weights scaled to sum to one. `0 < weights` is Mathlib's pointwise order: every weight is
non-negative and some weight is not zero. -/
noncomputable def
  normalize
    (weights  : Weights Edge)
    (positive : 0 < weights)
  :
    Simplex Edge
  :=
    .mk
      (fun e => (∑ e, weights e)⁻¹ * weights e)
      (fun e => mul_nonneg (inv_nonneg.mpr (Fintype.sum_pos positive).le) (positive.le e))
      (by
        rw [← Finset.mul_sum]
        exact inv_mul_cancel₀ (Fintype.sum_pos positive).ne')

/-- Scaling a normalized average back up recovers the weighted sum. -/
theorem
  sum_mul_normalize_dotProduct
    (value    : Weights Edge)
    (weights  : Weights Edge)
    (positive : 0 < weights)
  :
    (∑ e, weights e) * ((normalize weights positive).density ⬝ᵥ value) =
    weights ⬝ᵥ value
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
        mul_inv_cancel₀ (Fintype.sum_pos positive).ne',
        one_mul
    ]

end Simplex
