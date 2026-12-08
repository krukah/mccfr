import Mccfr.Game.Counterfactual.Skips
import Mccfr.Extensive.Prune
import Mccfr.Memory.Pruned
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
  {former : Strategy I}
  {latter : Strategy I}
  {choice : Choice I}
  {info   : I}
  {upper  : ℝ}
  {lower  : ℝ}

/-- Outside `choice`'s subtree, every edge but `choice` is worth the same whatever is played inside it. -/
theorem
  flow_eq_of_prunes
    (extensive : Extensive I)
    (prunes    : former.Prunes extensive.past choice latter)
    (outside   : ¬ choice.Below extensive.past info)
    (edge      : Menu info)
    (miss      : (⟨info, edge⟩ : Choice I) ≠ choice)
  :
    extensive.flow former info edge = extensive.flow latter info edge
  :=
    extensive.game.skips prunes outside miss (Info.player info) (fun _ => []) 1 extensive.recalled fun _ => by simp

/-- Outside `choice`'s subtree, every edge but `choice` gains the same whatever is played inside it. -/
theorem
  gain_flow_eq_of_prunes
    (extensive : Extensive I)
    (prunes    : former.Prunes extensive.past choice latter)
    (outside   : ¬ choice.Below extensive.past info)
    (edge      : Menu info)
    (miss      : (⟨info, edge⟩ : Choice I) ≠ choice)
  :
    Regret.gain (former info) (extensive.flow former info) edge =
    Regret.gain (former info) (extensive.flow latter info) edge
  :=
    by
    rw [
      Regret.gain_apply,
      Regret.gain_apply,
      extensive.flow_eq_of_prunes prunes outside edge miss,
      dotProduct,
      dotProduct
    ]
    refine congrArg (fun total => extensive.flow latter info edge - total) (Finset.sum_congr rfl fun a _ => ?_)
    by_cases hit : (⟨info, a⟩ : Choice I) = choice
    · rw [
        prunes.density_eq_zero hit,
        zero_mul,
        zero_mul
      ]
    · rw [extensive.flow_eq_of_prunes prunes outside a hit]

/-- One epoch keeps pruned memories pruned, their limit raised by the most `choice` can gain. -/
theorem
  pruned_pruneStep
    [DecidableEq E]
    (extensive : Extensive I)
    (inside    : Strategy I)
    {former    : Memory I}
    {latter    : Memory I}
    {limit     : ℝ}
    (above     : ∀ strategy, extensive.flow strategy choice.1 choice.2 ≤ upper)
    (below     : ∀ strategy, lower ≤ (strategy choice.1).density ⬝ᵥ extensive.flow strategy choice.1)
    (pruned    : former.Pruned extensive.past choice limit latter)
    (nonpos    : limit ≤ 0)
    (live      : ∃ e, 0 < former.regret choice.1 e)
  :
    (extensive.step former).Pruned extensive.past choice (limit + (upper - lower))
    (extensive.pruneStep choice inside latter)
  :=
    by
    have apart  := choice.not_below_self extensive.past
    have unused := Regret.current_density_eq_zero _ _ (pruned.1.trans nonpos) live
    have same   := Memory.current_eq_of_pruned pruned nonpos
    have prunes : former.current.Prunes extensive.past choice (inside.graft latter.current extensive.past choice) :=
      ⟨unused, fun info outside => (same info outside).trans (inside.graft_of_not_below latter.current outside).symm⟩
    obtain ⟨left, right, equal⟩ := pruned
    refine ⟨?_, ?_, fun info outside e miss => ?_⟩
    · rw [
        regret_step,
        Regret.gain_apply
      ]
      linarith [above former.current, below former.current]
    · rw [
          regret_pruneStep,
          Regret.gain_apply,
        ← inside.graft_of_not_below latter.current apart
      ]
      linarith [
        above (inside.graft latter.current extensive.past choice),
        below (inside.graft latter.current extensive.past choice)
      ]
    · rw [
          regret_step,
          regret_pruneStep,
          equal info outside e miss,
        ← same info outside,
          extensive.gain_flow_eq_of_prunes prunes outside e miss
      ]

/-- While `choice` cannot have regained positive regret, pruned CFR stays pruned against vanilla CFR. -/
theorem
  pruned_prune
    [DecidableEq E]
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
  :
    (extensive.solve (start + epochs)).Pruned extensive.past choice
    ((extensive.solve start).regret choice.1 choice.2 + epochs * (upper - lower))
    (extensive.prune choice inside start epochs)
  :=
    by
    induction epochs with
    | zero =>
      exact ⟨by simp, by simp [prune], fun _ _ _ _ => rfl⟩
    | succ epoch previous =>
      have sooner : (epoch : ℝ) ≤ span := Nat.cast_le.mpr (Nat.le_of_succ_le within)
      have room   := (add_le_add_right (mul_le_mul_of_nonneg_right sooner (sub_nonneg.mpr spread)) _).trans slack
      have next   := extensive.pruned_pruneStep (inside epoch) above below
        (previous (Nat.le_of_succ_le within)) room (live epoch within)
      rw [
          Nat.cast_succ,
          add_mul,
          one_mul,
        ← add_assoc ((extensive.solve start).regret choice.1 choice.2)
      ]
      exact next

/-- Regret-based pruning [Brown & Sandholm 2015]: once an edge's regret is so far below zero that `span` epochs
cannot bring it back, whatever is played below it for those epochs leaves every positive regret outside its
subtree as vanilla CFR has it. -/
theorem
  posPart_regret_prune
    [DecidableEq E]
    (extensive : Extensive I)
    (inside    : ℕ → Strategy I)
    (start     : ℕ)
    {choice    : Choice I}
    {upper     : ℝ}
    {lower     : ℝ}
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
    have room   := (add_le_add_right (mul_le_mul_of_nonneg_right sooner (sub_nonneg.mpr spread)) _).trans slack
    have pruned := extensive.pruned_prune inside start above below spread slack live epochs within
    exact (Memory.posPart_regret_eq_of_pruned pruned room info outside).symm

end Extensive
