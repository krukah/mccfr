import Mccfr.Simplex
namespace Simplex

variable
  {Edge : Type*}
  [Fintype Edge]

/-- Mean of the first `epochs` policies. Rust: `Profile::averaged_strategy`. -/
noncomputable def
  average
    (epochs   : ℕ)
    [NeZero epochs]
    (policies : ℕ → Simplex Edge)
  :
    Simplex Edge
  :=
    .mk
      (fun e => (epochs : ℝ)⁻¹ * ∑ t ∈ Finset.range epochs, (policies t).density e)
      (fun e =>
        by
        apply mul_nonneg
        · positivity
        · exact Finset.sum_nonneg fun t _ => (policies t).density_nonneg e)
      (by
        rw [
          ← Finset.mul_sum,
            Finset.sum_comm
        ]
        simp [sum_density])

end Simplex
