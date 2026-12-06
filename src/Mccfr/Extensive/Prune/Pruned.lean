import Mccfr.Extensive.Prune
import Mccfr.Extensive.Prune.Flow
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
  [DecidableEq E]
  {choice : Choice I}
  {upper  : ℝ}
  {lower  : ℝ}

/-- One epoch keeps pruned memories pruned, their limit raised by the most `choice` can gain. -/
theorem
  pruned_skip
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
    (extensive.skip choice inside latter)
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
          regret_skip,
          Regret.gain_apply,
        ← inside.graft_of_not_below latter.current apart
      ]
      linarith [
        above (inside.graft latter.current extensive.past choice),
        below (inside.graft latter.current extensive.past choice)
      ]
    · rw [
          regret_step,
          regret_skip,
          equal info outside e miss,
        ← same info outside,
          extensive.gain_flow_eq_of_prunes prunes outside e miss
      ]

/-- While `choice` cannot have regained positive regret, pruned CFR stays pruned against vanilla CFR. -/
theorem
  pruned_prune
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
      have room   : (extensive.solve start).regret choice.1 choice.2 + epoch * (upper - lower) ≤ 0 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr sooner) (sub_nonneg.mpr spread)]
      have next   := extensive.pruned_skip (inside epoch) above below
        (previous (Nat.le_of_succ_le within)) room (live epoch within)
      have cast   : (extensive.solve start).regret choice.1 choice.2 + ((epoch + 1 : ℕ) : ℝ) * (upper - lower) =
          (extensive.solve start).regret choice.1 choice.2 + epoch * (upper - lower) + (upper - lower) := by
        push_cast
        ring
      rw [cast]
      exact next

end Extensive
