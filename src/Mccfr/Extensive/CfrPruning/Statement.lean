import Mccfr.Extensive.CfrPruning.Regret

namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Info I E P]

/-- **Headline.** Pruning is safe: while regret matching cannot take an edge, whatever is played below it changes
no positive regret outside its subtree.

[Brown & Sandholm 2015], Theorem 1. The edge's regret is so negative that `span` epochs of gains within
`upper - lower` cannot make it positive, and its infoset has some positive regret to follow; then for `span` epochs
pruned CFR and vanilla CFR agree on every positive regret outside the edge's subtree. -/
theorem
  cfr_pruning_safe
    {choice    : Choice I}
    {upper     : ℝ}
    {lower     : ℝ}
    {span      : ℕ}
    [DecidableEq E]
    (extensive : Extensive I)
    (inside    : ℕ → Strategy I)
    (start     : ℕ)
    (above     : ∀ strategy, extensive.counterfactualTable strategy choice.1 choice.2 ≤ upper)
    (below     : ∀ strategy, lower ≤ (strategy choice.1).density ⬝ᵥ extensive.counterfactualTable strategy choice.1)
    (spread    : lower ≤ upper)
    (slack     : (extensive.cfrVanilla start).regret choice.1 choice.2 + span * (upper - lower) ≤ 0)
    (live      : ∀ t, t < span → ∃ e, 0 < (extensive.cfrVanilla (start + t)).regret choice.1 e)
    (epochs    : ℕ)
    (within    : epochs ≤ span)
    (info      : I)
    (outside   : ¬ choice.Below extensive.past info)
  :
    let pruned  := extensive.cfrPruning choice inside start epochs
    let vanilla := extensive.cfrVanilla (start + epochs)
    (pruned.regret info)⁺ = (vanilla.regret info)⁺
  :=
    Extensive.posPart_regret_cfrPruning extensive inside start above below spread slack live epochs within info
      outside

end Extensive
