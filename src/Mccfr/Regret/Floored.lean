import Mccfr.Regret.CumRegret
namespace Regret

variable
  {E : Type*}
  [Fintype E]

/-- Summed gains, floored at zero after every epoch: the `Q` of regret matching+ [Tammelin et al. 2015]. -/
noncomputable def
  floored
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (epochs         : ℕ)
  :
    Weights E
  :=
    match epochs with
    | 0     => 0
    | t + 1 => (floored policies counterfactual t + gain (policies t) (counterfactual t))⁺

theorem
  floored_zero
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
  :
    floored policies counterfactual 0 = 0
  :=
    rfl

theorem
  floored_succ
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (epoch          : ℕ)
  :
    floored policies counterfactual (epoch + 1) =
    (floored policies counterfactual epoch + gain (policies epoch) (counterfactual epoch))⁺
  :=
    rfl

theorem
  floored_nonneg
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (epochs         : ℕ)
  :
    0 ≤ floored policies counterfactual epochs
  :=
    by
    induction epochs with
    | zero =>
      exact le_refl 0
    | succ epoch _ =>
      exact posPart_nonneg _

/-- Any regret that starts at zero and floors each epoch's gain at zero is the floored regret. -/
theorem
  eq_floored
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (regret         : ℕ → Weights E)
    (zero           : regret 0 = 0)
    (succ           : ∀ t, regret (t + 1) = (regret t + gain (policies t) (counterfactual t))⁺)
    (epochs         : ℕ)
  :
    regret epochs = floored policies counterfactual epochs
  :=
    by
    induction epochs with
    | zero =>
      exact zero
    | succ epoch previous =>
      rw [
        succ,
        previous,
        floored_succ
      ]

/-- Floored regret dominates regret: [Tammelin et al. 2015], Lemma 1. -/
theorem
  cumRegret_le_floored
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (epochs         : ℕ)
  :
    cumRegret policies counterfactual epochs ≤
    floored   policies counterfactual epochs
  :=
    by
    induction epochs with
    | zero =>
      rw [cumRegret_zero]
      exact le_refl 0
    | succ epoch previous =>
      rw [cumRegret_succ]
      exact (add_le_add_left previous _).trans (le_posPart _)

/-- Under non-decreasing weights, floored regret at the last weight dominates weighted regret: [Tammelin et al.
2015], Lemma 3, and [Brown & Sandholm 2019a], Lemma 1 for regret matching+. -/
theorem
  cumRegret_smul_le_smul_floored
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    {weights        : ℕ → ℝ}
    (monotone       : Monotone weights)
    (semipos        : 0 ≤ weights 0)
    (epochs         : ℕ)
  :
    cumRegret policies (fun t => weights t • counterfactual t) epochs ≤
    weights (epochs - 1) • floored policies counterfactual epochs
  :=
    by
    induction epochs with
    | zero =>
      rw [
        cumRegret_zero,
        floored_zero,
        smul_zero
      ]
    | succ epoch previous =>
      have heavier := monotone (Nat.sub_le epoch 1)
      have weighty := semipos.trans (monotone (Nat.zero_le epoch))
      have earlier := smul_le_smul_of_nonneg_right heavier (floored_nonneg policies counterfactual epoch)
      have floors  := smul_le_smul_of_nonneg_left
        (le_posPart (floored policies counterfactual epoch + gain (policies epoch) (counterfactual epoch))) weighty
      rw [
        cumRegret_succ,
        map_smul,
        Nat.add_sub_cancel,
        floored_succ
      ]
      rw [smul_add] at floors
      exact (add_le_add_left (previous.trans earlier) _).trans floors

end Regret
