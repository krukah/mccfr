import Mccfr.Simplex
namespace Simplex

variable
  {Edge : Type*}
  [CfrEdge Edge]

/-- Mean of the first `epochs` policies. Rust: `Profile::averaged_strategy`. -/
noncomputable def
  averagedStrategy
    (epochs   : ℕ)
    [NeZero epochs]
    (policies : ℕ → Simplex Edge)
  :
    Simplex Edge
  where
    density e := (epochs : ℝ)⁻¹ * ∑ t ∈ Finset.range epochs, (policies t).density e
    semipos e :=
      by
      apply mul_nonneg
      · positivity
      · exact Finset.sum_nonneg fun t _ => (policies t).semipos e
    unitary   :=
      by
      rw [
        ← Finset.mul_sum,
          Finset.sum_comm
      ]
      simp only [
        unitary,
        Finset.sum_const,
        Finset.card_range,
        nsmul_eq_mul,
        mul_one
      ]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne epochs))

end Simplex
