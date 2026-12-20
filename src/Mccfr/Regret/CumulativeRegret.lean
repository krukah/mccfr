import Mccfr.Regret.InstantaneousRegret
namespace Regret

variable
  [Fintype E]

/-- Summed instantaneous regrets of the first `epochs` policies. -/
noncomputable def
  cumulativeRegret
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (epochs         : ℕ)
  :
    Weights E
  :=
    ∑ t ∈ Finset.range epochs, instantaneousRegret (policies t) (counterfactual t)

theorem
  cumulativeRegret_zero
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
  :
    cumulativeRegret policies counterfactual 0 = 0
  :=
    rfl

theorem
  cumulativeRegret_succ
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (epoch          : ℕ)
  :
    cumulativeRegret policies counterfactual (epoch + 1) =
    cumulativeRegret policies counterfactual epoch + instantaneousRegret (policies epoch) (counterfactual epoch)
  :=
    by
    simp [
      cumulativeRegret,
      Finset.sum_range_succ
    ]

/-- Any regret that starts at zero and adds each epoch's instantaneous regret is the cumulative regret. -/
theorem
  eq_cumulativeRegret
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (regret         : ℕ → Weights E)
    (zero           : regret 0 = 0)
    (succ           : ∀ t, regret (t + 1) = regret t + instantaneousRegret (policies t) (counterfactual t))
    (epochs         : ℕ)
  :
    regret epochs = cumulativeRegret policies counterfactual epochs
  :=
    (Finset.sum_range_induction _ regret zero epochs fun t _ => succ t).symm

end Regret
