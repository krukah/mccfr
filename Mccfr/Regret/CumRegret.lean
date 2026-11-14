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
    cumRegret policies cfactual (epoch + 1) =
    cumRegret policies cfactual epoch + gain (policies epoch) (cfactual epoch)
  :=
    by
    simp [
      cumRegret,
      Finset.sum_range_succ
    ]

/-- Any regret that starts at zero and adds each epoch's gain is the cumulative regret. -/
theorem
  eq_cumRegret
    (policies : ℕ → Simplex Edge)
    (cfactual : ℕ → Weights Edge)
    (regret   : ℕ → Weights Edge)
    (zero     : regret 0 = 0)
    (succ     : ∀ t, regret (t + 1) = regret t + gain (policies t) (cfactual t))
    (epochs   : ℕ)
  :
    regret epochs = cumRegret policies cfactual epochs
  :=
    by
    induction epochs with
    | zero =>
      rw [
        zero,
        cumRegret_zero
      ]
    | succ epoch previous =>
      rw [
        succ,
        previous,
        cumRegret_succ
      ]

end Regret
