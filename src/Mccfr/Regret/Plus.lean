import Mccfr.Regret.MatchedPlus
import Mccfr.Regret.Blackwell
namespace Regret

variable
  {E : Type*}
  [Fintype E]
  [Nonempty E]

theorem
  potential_floored_le
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (matched        : MatchedPlus policies counterfactual)
    {range          : ℝ}
    (bounded        : ∀ t, Metric.diam (Set.range (counterfactual t)) ≤ range)
    (epochs         : ℕ)
  :
    potential (floored policies counterfactual epochs) ≤
    range ^ 2 * (Fintype.card E * epochs)
  :=
    by
    induction epochs with
    | zero =>
      simp [
        potential,
        floored_zero
      ]
    | succ epoch previous =>
      rw [
        floored_succ,
        potential_posPart,
        matched epoch
      ]
      have step := potential_add_gain_le (floored policies counterfactual epoch) (bounded epoch)
      push_cast
      linarith

/-- Regret matching+ keeps floored regret below `range √(|E| epochs)`: [Tammelin et al. 2015], Lemma 2. -/
theorem
  floored_le
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (matched        : MatchedPlus policies counterfactual)
    {range          : ℝ}
    (bounded        : ∀ t, Metric.diam (Set.range (counterfactual t)) ≤ range)
    (epochs         : ℕ)
    (edge           : E)
  :
    floored policies counterfactual epochs edge ≤
    blackwell E range epochs
  :=
    by
    have semipos := Metric.diam_nonneg.trans (bounded 0)
    calc floored policies counterfactual epochs edge
      _ ≤ √(potential (floored policies counterfactual epochs)) := le_sqrt_potential _ edge
      _ ≤ √(range ^ 2 * (Fintype.card E * epochs)) :=
        Real.sqrt_le_sqrt (potential_floored_le policies counterfactual matched bounded epochs)
      _ = blackwell E range epochs := sqrt_sq_mul_eq_blackwell semipos epochs

/-- Regret matching+ keeps regret below `range √(|E| epochs)`: [Tammelin et al. 2015], Theorem 1. -/
theorem
  cumRegret_le_of_matchedPlus
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (matched        : MatchedPlus policies counterfactual)
    {range          : ℝ}
    (bounded        : ∀ t, Metric.diam (Set.range (counterfactual t)) ≤ range)
    (epochs         : ℕ)
    (edge           : E)
  :
    cumRegret policies counterfactual epochs edge ≤
    blackwell E range epochs
  :=
    (cumRegret_le_floored policies counterfactual epochs edge).trans
      (floored_le policies counterfactual matched bounded epochs edge)

/-- Regret matching+ keeps regret under non-decreasing weights below the last weight times `range √(|E| epochs)`:
the step from regret to weighted regret in [Tammelin et al. 2015], Theorem 3, and [Brown & Sandholm 2019a],
Theorem 1. -/
theorem
  cumRegret_smul_le_of_matchedPlus
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (matched        : MatchedPlus policies counterfactual)
    {weights        : ℕ → ℝ}
    (monotone       : Monotone weights)
    (semipos        : 0 ≤ weights 0)
    {range          : ℝ}
    (bounded        : ∀ t, Metric.diam (Set.range (counterfactual t)) ≤ range)
    (epochs         : ℕ)
    (edge           : E)
  :
    cumRegret policies (fun t => weights t • counterfactual t) epochs edge ≤
    weights (epochs - 1) * blackwell E range epochs
  :=
    (cumRegret_smul_le_smul_floored policies counterfactual monotone semipos epochs edge).trans
      (mul_le_mul_of_nonneg_left
        (floored_le policies counterfactual matched bounded epochs edge)
        (semipos.trans (monotone (Nat.zero_le (epochs - 1)))))

end Regret
