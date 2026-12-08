import Mccfr.Regret.Gain
namespace Regret

variable
  {E : Type*}
  [Fintype E]

/-- Summed gains of the first `epochs` policies. -/
noncomputable def
  cumRegret
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (epochs         : ℕ)
  :
    Weights E
  :=
    ∑ t ∈ Finset.range epochs, gain (policies t) (counterfactual t)

theorem
  cumRegret_zero
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
  :
    cumRegret policies counterfactual 0 = 0
  :=
    by
    simp [cumRegret]

theorem
  cumRegret_succ
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (epoch          : ℕ)
  :
    cumRegret policies counterfactual (epoch + 1) =
    cumRegret policies counterfactual epoch + gain (policies epoch) (counterfactual epoch)
  :=
    by
    simp [
      cumRegret,
      Finset.sum_range_succ
    ]

/-- Any regret that starts at zero and adds each epoch's gain is the cumulative regret. -/
theorem
  eq_cumRegret
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (regret         : ℕ → Weights E)
    (zero           : regret 0 = 0)
    (succ           : ∀ t, regret (t + 1) = regret t + gain (policies t) (counterfactual t))
    (epochs         : ℕ)
  :
    regret epochs = cumRegret policies counterfactual epochs
  :=
    (Finset.sum_range_induction _ regret zero epochs fun t _ => succ t).symm

end Regret
