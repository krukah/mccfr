import Mccfr.Regret.Gain
namespace Regret

variable
  {Edge : Type*}
  [CfrEdge Edge]

/-- Summed gains of the first `epochs` policies. Rust: `Profile::cum_regret`. -/
noncomputable def
  cumRegret
    (policies : ℕ → Simplex Edge)
    (cfactual : ℕ → Weights Edge)
    (epochs   : ℕ)
  :
    Weights Edge
  :=
    ∑ t ∈ Finset.range epochs, gain (policies t) (cfactual t)

theorem
  cumRegret_zero
    (policies : ℕ → Simplex Edge)
    (cfactual : ℕ → Weights Edge)
  :
    cumRegret policies cfactual 0 = 0
  :=
    by
    simp [cumRegret]

theorem
  cumRegret_succ
    (policies : ℕ → Simplex Edge)
    (cfactual : ℕ → Weights Edge)
    (epoch    : ℕ)
  :
    cumRegret policies cfactual (epoch + 1) = cumRegret policies cfactual epoch + gain (policies epoch) (cfactual epoch)
  :=
    by
    simp [
      cumRegret,
      Finset.sum_range_succ
    ]

end Regret
