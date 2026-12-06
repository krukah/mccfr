import Mccfr.Extensive.Prune.Pruned
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [DecidableEq I]
  [DecidableEq E]
  {choice : Choice I}
  {upper  : ℝ}
  {lower  : ℝ}

/-- Regret-based pruning [Brown & Sandholm 2015]: once an edge's regret is so far below zero that `span` epochs
cannot bring it back, whatever is played below it for those epochs leaves every positive regret outside its
subtree as vanilla CFR has it. -/
theorem
  posPart_regret_prune
    (extensive : Extensive I)
    (inside    : ℕ → Strategy I)
    (start     : ℕ)
    {span      : ℕ}
    (above     : ∀ strategy, extensive.flow strategy choice.1 choice.2 ≤ upper)
    (below     : ∀ strategy, lower ≤ (strategy choice.1).density ⬝ᵥ extensive.flow strategy choice.1)
    (spread    : lower ≤ upper)
    (slack     : (extensive.solve start).regret choice.1 choice.2 + span * (upper - lower) ≤ 0)
    (live      : ∀ t, t < span → ∃ e, 0 < (extensive.solve (start + t)).regret choice.1 e)
    (epochs    : ℕ)
    (within    : epochs ≤ span)
    (info      : I)
    (outside   : ¬ choice.Below extensive.past info)
  :
    ((extensive.prune choice inside start epochs).regret info)⁺ =
    ((extensive.solve (start + epochs)).regret info)⁺
  :=
    by
    have sooner : (epochs : ℝ) ≤ span := Nat.cast_le.mpr within
    have room   : (extensive.solve start).regret choice.1 choice.2 + epochs * (upper - lower) ≤ 0 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr sooner) (sub_nonneg.mpr spread)]
    have pruned := extensive.pruned_prune inside start above below spread slack live epochs within
    exact (Memory.posPart_regret_eq_of_pruned pruned room info outside).symm

/-- Pruned CFR plays what vanilla CFR plays outside the pruned subtree. -/
theorem
  current_prune
    (extensive : Extensive I)
    (inside    : ℕ → Strategy I)
    (start     : ℕ)
    {span      : ℕ}
    (above     : ∀ strategy, extensive.flow strategy choice.1 choice.2 ≤ upper)
    (below     : ∀ strategy, lower ≤ (strategy choice.1).density ⬝ᵥ extensive.flow strategy choice.1)
    (spread    : lower ≤ upper)
    (slack     : (extensive.solve start).regret choice.1 choice.2 + span * (upper - lower) ≤ 0)
    (live      : ∀ t, t < span → ∃ e, 0 < (extensive.solve (start + t)).regret choice.1 e)
    (epochs    : ℕ)
    (within    : epochs ≤ span)
    (info      : I)
    (outside   : ¬ choice.Below extensive.past info)
  :
    (extensive.prune choice inside start epochs).current info = extensive.played (start + epochs) info
  :=
    Regret.current_congr
      (extensive.posPart_regret_prune inside start above below spread slack live epochs within info outside)

end Extensive
