import Mccfr.Regret.Blackwell

namespace Regret

/-- **Headline.** Regret matching's cumulative regret grows no faster than `√epochs`.

[Hart & Mas-Colell 2000] [Blackwell 1956]. Against any values that spread within `range` at every epoch, every
edge's cumulative regret stays below `range √(|E| epochs)`. -/
theorem
  regret_matching_cumulativeRegret_le
    {E              : Type*}
    {range          : ℝ}
    [Fintype E]
    [Nonempty E]
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (matched        : Regret.Matched policies counterfactual)
    (bounded        : ∀ t, Metric.diam (Set.range (counterfactual t)) ≤ range)
    (epochs         : ℕ)
    (edge           : E)
  :
    let ε      := Regret.blackwell E range epochs
    let regret := Regret.cumulativeRegret policies counterfactual epochs edge
    regret ≤ ε
  :=
    Regret.cumulativeRegret_le policies counterfactual matched bounded epochs edge

end Regret
