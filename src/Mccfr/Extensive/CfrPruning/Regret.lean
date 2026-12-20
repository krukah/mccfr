import Mccfr.Game.Counterfactual.Unchanged
import Mccfr.Extensive.CfrPruning
import Mccfr.Memory.AgreesOutside
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Info I E P]
  {former : Strategy I}
  {latter : Strategy I}
  {choice : Choice I}
  {info   : I}
  {upper  : ℝ}
  {lower  : ℝ}

/-- Outside `choice`'s subtree, every edge but `choice` is worth the same whatever is played inside it. -/
theorem
  counterfactualTable_eq_of_prunes
    (extensive : Extensive I)
    (prunes    : former.Prunes extensive.past choice latter)
    (outside   : ¬ choice.Below extensive.past info)
    (edge      : Menu info)
    (miss      : (⟨info, edge⟩ : Choice I) ≠ choice)
  :
    extensive.counterfactualTable former info edge = extensive.counterfactualTable latter info edge
  :=
    extensive.game.counterfactualUnchanged prunes outside miss (Info.player info) (fun _ => []) 1 extensive.recalled
      fun _ => by simp

/-- Outside `choice`'s subtree, every edge but `choice` gains the same whatever is played inside it. -/
theorem
  instantaneousRegret_counterfactualTable_eq_of_prunes
    (extensive : Extensive I)
    (prunes    : former.Prunes extensive.past choice latter)
    (outside   : ¬ choice.Below extensive.past info)
    (edge      : Menu info)
    (miss      : (⟨info, edge⟩ : Choice I) ≠ choice)
  :
    Regret.instantaneousRegret (former info) (extensive.counterfactualTable former info) edge =
    Regret.instantaneousRegret (former info) (extensive.counterfactualTable latter info) edge
  :=
    by
    rw [
      Regret.instantaneousRegret_apply,
      Regret.instantaneousRegret_apply,
      extensive.counterfactualTable_eq_of_prunes prunes outside edge miss
    ]
    refine congrArg (fun total => extensive.counterfactualTable latter info edge - total)
      (Finset.sum_congr rfl fun a _ => ?_)
    by_cases hit : (⟨info, a⟩ : Choice I) = choice
    · rw [
        prunes.density_eq_zero hit,
        zero_mul,
        zero_mul
      ]
    · rw [extensive.counterfactualTable_eq_of_prunes prunes outside a hit]

/-- One epoch keeps pruned memories pruned, their limit raised by the most `choice` can gain. -/
theorem
  agreesOutside_cfrPruningStep
    [DecidableEq E]
    (extensive : Extensive I)
    (inside    : Strategy I)
    {former    : Memory I}
    {latter    : Memory I}
    {limit     : ℝ}
    (above     : ∀ strategy, extensive.counterfactualTable strategy choice.1 choice.2 ≤ upper)
    (below     : ∀ strategy, lower ≤ (strategy choice.1).density ⬝ᵥ extensive.counterfactualTable strategy choice.1)
    (pruned    : former.AgreesOutside extensive.past choice limit latter)
    (nonpos    : limit ≤ 0)
    (live      : ∃ e, 0 < former.regret choice.1 e)
  :
    (extensive.cfrVanillaStep former).AgreesOutside extensive.past choice (limit + (upper - lower))
    (extensive.cfrPruningStep choice inside latter)
  :=
    by
    have apart  := choice.not_below_self extensive.past
    have unused := Regret.matching_density_eq_zero _ _ (pruned.1.trans nonpos) live
    have same   :
        ∀ info, ¬ choice.Below extensive.past info → former.currentStrategy info = latter.currentStrategy info :=
      fun info outside => Regret.matching_congr (Memory.posPart_regret_eq_of_agreesOutside pruned nonpos info outside)
    have prunes :
        former.currentStrategy.Prunes extensive.past choice
          (inside.graft latter.currentStrategy extensive.past choice) :=
      ⟨unused, fun info outside =>
        (same info outside).trans (inside.graft_of_not_below latter.currentStrategy outside).symm⟩
    obtain ⟨left, right, equal⟩ := pruned
    refine ⟨?_, ?_, fun info outside e miss => ?_⟩
    · rw [
        regret_cfrVanillaStep,
        Regret.instantaneousRegret_apply
      ]
      linarith [above former.currentStrategy, below former.currentStrategy]
    · rw [
          regret_cfrPruningStep,
          Regret.instantaneousRegret_apply,
        ← inside.graft_of_not_below latter.currentStrategy apart
      ]
      linarith [
        above (inside.graft latter.currentStrategy extensive.past choice),
        below (inside.graft latter.currentStrategy extensive.past choice)
      ]
    · rw [
          regret_cfrVanillaStep,
          regret_cfrPruningStep,
          equal info outside e miss,
        ← same info outside,
          extensive.instantaneousRegret_counterfactualTable_eq_of_prunes prunes outside e miss
      ]

/-- While `choice` cannot have regained positive regret, pruned CFR stays pruned against vanilla CFR. -/
theorem
  agreesOutside_cfrPruning
    [DecidableEq E]
    (extensive : Extensive I)
    (inside    : ℕ → Strategy I)
    (start     : ℕ)
    {span      : ℕ}
    (above     : ∀ strategy, extensive.counterfactualTable strategy choice.1 choice.2 ≤ upper)
    (below     : ∀ strategy, lower ≤ (strategy choice.1).density ⬝ᵥ extensive.counterfactualTable strategy choice.1)
    (spread    : lower ≤ upper)
    (slack     : (extensive.cfrVanilla start).regret choice.1 choice.2 + span * (upper - lower) ≤ 0)
    (live      : ∀ t, t < span → ∃ e, 0 < (extensive.cfrVanilla (start + t)).regret choice.1 e)
    (epochs    : ℕ)
    (within    : epochs ≤ span)
  :
    (extensive.cfrVanilla (start + epochs)).AgreesOutside extensive.past choice
    ((extensive.cfrVanilla start).regret choice.1 choice.2 + epochs * (upper - lower))
    (extensive.cfrPruning choice inside start epochs)
  :=
    by
    induction epochs with
    | zero =>
      exact ⟨by simp, by simp [cfrPruning], fun _ _ _ _ => rfl⟩
    | succ epoch previous =>
      have sooner : (epoch : ℝ) ≤ span := Nat.cast_le.mpr (Nat.le_of_succ_le within)
      rw [
          Nat.cast_succ,
          add_one_mul,
        ← add_assoc ((extensive.cfrVanilla start).regret choice.1 choice.2)
      ]
      exact extensive.agreesOutside_cfrPruningStep (inside epoch) above below
        (previous (Nat.le_of_succ_le within)) (by nlinarith) (live epoch within)

/-- Regret-based pruning [Brown & Sandholm 2015]: once an edge's regret is so far below zero that `span` epochs
cannot bring it back, whatever is played below it for those epochs leaves every positive regret outside its
subtree as vanilla CFR has it. -/
theorem
  posPart_regret_cfrPruning
    [DecidableEq E]
    (extensive : Extensive I)
    (inside    : ℕ → Strategy I)
    (start     : ℕ)
    {choice    : Choice I}
    {upper     : ℝ}
    {lower     : ℝ}
    {span      : ℕ}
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
    ((extensive.cfrPruning choice inside start epochs).regret info)⁺ =
    ((extensive.cfrVanilla (start + epochs)).regret info)⁺
  :=
    by
    have sooner : (epochs : ℝ) ≤ span := Nat.cast_le.mpr within
    have pruned := extensive.agreesOutside_cfrPruning inside start above below spread slack live epochs within
    exact (Memory.posPart_regret_eq_of_agreesOutside pruned (by nlinarith) info outside).symm

end Extensive
