import Mccfr.Simplex
namespace Simplex

variable
  {E : Type*}
  [Fintype E]

/-- Positive weights scaled to sum to one. `0 < weights` is Mathlib's pointwise order: every weight is
non-negative and some weight is not zero. -/
noncomputable def
  normalize
    (weights  : Weights E)
    (positive : 0 < weights)
  :
    Simplex E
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
    (value    : Weights E)
    (weights  : Weights E)
    (positive : 0 < weights)
  :
    (∑ e, weights e) * ((normalize weights positive).density ⬝ᵥ value) =
    weights ⬝ᵥ value
  :=
    by
    simp [
        normalize,
        dotProduct,
        mul_assoc,
      ← Finset.mul_sum,
        (Fintype.sum_pos positive).ne'
    ]

end Simplex
