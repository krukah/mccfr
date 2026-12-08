import Mccfr.Regret.Blackwell
namespace Regret

variable
  {E : Type*}
  [Fintype E]
  [Nonempty E]

/-- Regret matching on weighted values keeps weighted regret below `range √(|E| ∑ weights²)`: the regret bound
behind Linear CFR in [Brown & Sandholm 2019a]. -/
theorem
  cumRegret_smul_le
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (weights        : ℕ → ℝ)
    (matched        : Matched policies (fun t => weights t • counterfactual t))
    {range          : ℝ}
    (bounded        : ∀ t, Metric.diam (Set.range (counterfactual t)) ≤ range)
    (epochs         : ℕ)
    (edge           : E)
  :
    cumRegret policies (fun t => weights t • counterfactual t) epochs edge ≤
    √(∑ t ∈ Finset.range epochs, weights t ^ 2) * blackwell E range 1
  :=
    by
    have semipos := Metric.diam_nonneg.trans (bounded 0)
    calc cumRegret policies (fun t => weights t • counterfactual t) epochs edge
      _ ≤ √(potential (cumRegret policies (fun t => weights t • counterfactual t) epochs)) := le_sqrt_potential _ edge
      _ ≤ √(range ^ 2 * (Fintype.card E * ∑ t ∈ Finset.range epochs, weights t ^ 2)) :=
        Real.sqrt_le_sqrt (potential_cumRegret_smul_le policies counterfactual weights matched bounded epochs)
      _ = √(∑ t ∈ Finset.range epochs, weights t ^ 2) * blackwell E range 1 := by
        rw [
          blackwell,
          Nat.cast_one,
          mul_one,
          Real.sqrt_mul (sq_nonneg range),
          Real.sqrt_sq semipos,
          Real.sqrt_mul (Nat.cast_nonneg _)
        ]
        ring

end Regret
