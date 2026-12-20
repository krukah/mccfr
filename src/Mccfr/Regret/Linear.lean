import Mccfr.Regret.Blackwell
namespace Regret

variable
  [Fintype E]
  [Nonempty E]

/-- Regret matching on weighted values keeps weighted regret below `range √(|E| ∑ weights²)`: the regret bound
behind Linear CFR in [Brown & Sandholm 2019a]. -/
theorem
  cumulativeRegret_smul_le
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (weights        : ℕ → ℝ)
    (matched        : Matched policies (fun t => weights t • counterfactual t))
    {range          : ℝ}
    (bounded        : ∀ t, Metric.diam (Set.range (counterfactual t)) ≤ range)
    (epochs         : ℕ)
    (edge           : E)
  :
    cumulativeRegret policies (fun t => weights t • counterfactual t) epochs edge ≤
    √(∑ t ∈ Finset.range epochs, weights t ^ 2) * blackwell E range 1
  :=
    by
    have budget := potential_le _ (cumulativeRegret_zero policies _)
      (fun t => (congrArg potential (cumulativeRegret_succ policies _ t)).le) matched
      (fun t => Weights.diam_range_smul_le (weights t) (bounded t)) epochs
    refine (le_blackwell_of_potential_le (Metric.diam_nonneg.trans (bounded 0)) budget edge).trans_eq ?_
    simp [
      blackwell,
      Real.sqrt_mul
    ]
    ring

end Regret
