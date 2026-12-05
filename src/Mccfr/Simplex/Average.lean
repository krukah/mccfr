import Mccfr.Simplex
namespace Simplex

variable
  {E : Type*}
  [Fintype E]

/-- Mean of the first `epochs` policies. Rust: `Profile::averaged_strategy`. -/
noncomputable def
  average
    (epochs   : ℕ)
    [NeZero epochs]
    (policies : ℕ → Simplex E)
  :
    Simplex E
  :=
    .mk
      (fun e => (Finset.range epochs).expect fun t => (policies t).density e)
      (fun e => Finset.expect_nonneg fun t _ => (policies t).density_nonneg e)
      (by
        rw [← Finset.expect_sum_comm]
        simp [
          sum_density,
          Finset.expect_const,
          NeZero.ne
        ])

end Simplex
