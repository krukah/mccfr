import Mccfr.Extensive.Blackwell.Allowance
import Mccfr.Table
namespace Extensive

variable
  (I : Type*)
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [Fintype I]

/-- What a run's budget averages to at `player`: Blackwell's bound plus each infoset's noise's root-epochs growth. -/
noncomputable def
  rate
    (bound  : ℝ)
    (epochs : ℕ)
    (player : P)
  :
    ℝ
  :=
    allowance I bound epochs (4 * bound * √epochs) player

/-- Blackwell's bound plus a size per edge within `slack` stays within the allowance. -/
theorem
  add_sum_le_allowance
    (bound  : ℝ)
    (epochs : ℕ)
    (player : P)
    {size   : Table I}
    {slack  : ℝ}
    (within : ∀ info e, size info e ≤ slack)
  :
    blackwell I bound epochs player + ∑ info ∈ (myturn player : Finset I), ∑ e, size info e ≤
    allowance I bound epochs slack player
  :=
    add_le_add le_rfl (Finset.sum_le_sum fun info _ =>
      (Finset.sum_le_card_nsmul _ _ _ fun e _ => within info e).trans_eq (by simp))

/-- The rate is linear in the bound. -/
theorem
  rate_div
    (bound  : ℝ)
    (floor  : ℝ)
    (epochs : ℕ)
    (player : P)
  :
    rate I (bound / floor) epochs player = rate I bound epochs player / floor
  :=
    (congrArg (fun slack => allowance I (bound / floor) epochs slack player) (by ring)).trans
      (allowance_div I bound floor epochs _ player)

end Extensive
