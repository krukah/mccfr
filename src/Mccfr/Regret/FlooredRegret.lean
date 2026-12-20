import Mccfr.Regret.CumulativeRegret
namespace Regret

variable
  {E : Type*}
  [Fintype E]

/-- Summed instantaneous regrets, floored at zero after every epoch: the `Q` of regret matching+
[Tammelin et al. 2015]. -/
noncomputable def
  flooredRegret
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (epochs         : ℕ)
  :
    Weights E
  :=
    match epochs with
    | 0     => 0
    | t + 1 => (flooredRegret policies counterfactual t + instantaneousRegret (policies t) (counterfactual t))⁺

theorem
  flooredRegret_succ
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (epoch          : ℕ)
  :
    flooredRegret policies counterfactual (epoch + 1) =
    (flooredRegret policies counterfactual epoch + instantaneousRegret (policies epoch) (counterfactual epoch))⁺
  :=
    rfl

theorem
  flooredRegret_nonneg
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (epochs         : ℕ)
  :
    0 ≤ flooredRegret policies counterfactual epochs
  :=
    match epochs with
    | 0     => le_refl 0
    | _ + 1 => posPart_nonneg _

/-- Under non-decreasing weights, floored regret at the last weight dominates weighted regret: [Tammelin et al.
2015], Lemma 3, and [Brown & Sandholm 2019a], Lemma 1 for regret matching+. -/
theorem
  cumulativeRegret_smul_le_smul_flooredRegret
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    {weights        : ℕ → ℝ}
    (monotone       : Monotone weights)
    (semipos        : 0 ≤ weights 0)
    (epochs         : ℕ)
  :
    cumulativeRegret policies (fun t => weights t • counterfactual t) epochs ≤
    weights (epochs - 1) • flooredRegret policies counterfactual epochs
  :=
    by
    induction epochs with
    | zero =>
      exact (smul_zero _).ge
    | succ epoch previous =>
      have earlier :
          weights (epoch - 1) • flooredRegret policies counterfactual epoch
            ≤ weights epoch       • flooredRegret policies counterfactual epoch :=
        smul_le_smul_of_nonneg_right (monotone (Nat.sub_le epoch 1))
          (flooredRegret_nonneg policies counterfactual epoch)
      rw [
        cumulativeRegret_succ,
        map_smul,
        Nat.add_sub_cancel,
        flooredRegret_succ
      ]
      refine (add_le_add_left (previous.trans earlier) _).trans ?_
      rw [← smul_add]
      exact smul_le_smul_of_nonneg_left (le_posPart _) (semipos.trans (monotone (Nat.zero_le epoch)))

/-- Floored regret dominates regret: [Tammelin et al. 2015], Lemma 1. -/
theorem
  cumulativeRegret_le_flooredRegret
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (epochs         : ℕ)
  :
    cumulativeRegret policies counterfactual epochs ≤
    flooredRegret   policies counterfactual epochs
  :=
    by
    simpa using
      cumulativeRegret_smul_le_smul_flooredRegret policies counterfactual (weights := fun _ => 1) monotone_const
        zero_le_one epochs

end Regret
