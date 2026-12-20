import Mccfr.Regret.MatchedPlus
import Mccfr.Regret.Blackwell
namespace Regret

variable
  [Fintype E]
  [Nonempty E]
  {range : ℝ}

/-- Regret matching+ keeps floored regret below `range √(|E| epochs)`: [Tammelin et al. 2015], Lemma 2. -/
theorem
  flooredRegret_le
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (matched        : MatchedPlus policies counterfactual)
    (bounded        : ∀ t, Metric.diam (Set.range (counterfactual t)) ≤ range)
    (epochs         : ℕ)
    (edge           : E)
  :
    flooredRegret policies counterfactual epochs edge ≤
    blackwell E range epochs
  :=
    le_blackwell_of_potential_le (Metric.diam_nonneg.trans (bounded 0))
      (by simpa using (potential_le _ rfl
        (fun t => by rw [flooredRegret_succ, potential_posPart]) matched
        (weights := 1) (fun t => by simpa using bounded t) epochs)) edge

/-- Regret matching+ keeps regret below `range √(|E| epochs)`: [Tammelin et al. 2015], Theorem 1. -/
theorem
  cumulativeRegret_le_of_matchedPlus
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (matched        : MatchedPlus policies counterfactual)
    (bounded        : ∀ t, Metric.diam (Set.range (counterfactual t)) ≤ range)
    (epochs         : ℕ)
    (edge           : E)
  :
    cumulativeRegret policies counterfactual epochs edge ≤
    blackwell E range epochs
  :=
    (cumulativeRegret_le_flooredRegret policies counterfactual epochs edge).trans
      (flooredRegret_le policies counterfactual matched bounded epochs edge)

/-- Regret matching+ keeps regret under non-decreasing weights below the last weight times `range √(|E| epochs)`:
the step from regret to weighted regret in [Tammelin et al. 2015], Theorem 3, and [Brown & Sandholm 2019a],
Theorem 1. -/
theorem
  cumulativeRegret_smul_le_of_matchedPlus
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (matched        : MatchedPlus policies counterfactual)
    {weights        : ℕ → ℝ}
    (monotone       : Monotone weights)
    (semipos        : 0 ≤ weights 0)
    (bounded        : ∀ t, Metric.diam (Set.range (counterfactual t)) ≤ range)
    (epochs         : ℕ)
    (edge           : E)
  :
    cumulativeRegret policies (fun t => weights t • counterfactual t) epochs edge ≤
    weights (epochs - 1) * blackwell E range epochs
  :=
    by
    calc cumulativeRegret policies (fun t => weights t • counterfactual t) epochs edge
      _ ≤ weights (epochs - 1) * flooredRegret policies counterfactual epochs edge :=
        cumulativeRegret_smul_le_smul_flooredRegret policies counterfactual monotone semipos epochs edge
      _ ≤ weights (epochs - 1) * blackwell E range epochs                    :=
        mul_le_mul_of_nonneg_left (flooredRegret_le policies counterfactual matched bounded epochs edge)
          (semipos.trans (monotone (Nat.zero_le (epochs - 1))))

end Regret
