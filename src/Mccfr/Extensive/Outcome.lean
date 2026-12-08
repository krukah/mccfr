import Mccfr.Extensive.Samples
import Mccfr.Game.Outcome.Draws
import Mccfr.Game.Outcome.Unbiased
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- An exploration that gives every edge at least `chance`, as mixing with uniform play does, has at least
`chance ^ (depth + 1)` of every history, in a game whose players choose at most `depth` times before any infoset:
a `floor` for outcome sampling. -/
theorem
  pow_le_reach_cons_past
    (extensive : Extensive I)
    (explore   : Strategy I)
    {chance    : ℝ}
    (semipos   : 0 ≤ chance)
    (unit      : chance ≤ 1)
    (dense     : ∀ info a, chance ≤ (explore info).density a)
    {depth     : ℕ}
    (shallow   : ∀ info, (extensive.past info).length ≤ depth)
    (info      : I)
    (edge      : Menu info)
  :
    chance ^ (depth + 1) ≤ explore.reach (⟨info, edge⟩ :: extensive.past info)
  :=
    (pow_le_pow_of_le_one semipos unit (Nat.succ_le_succ (shallow info))).trans
      (explore.pow_length_le_reach semipos dense (⟨info, edge⟩ :: extensive.past info))

variable
  [DecidableEq I]
  [DecidableEq E]

/-- One outcome-sampled walk per player, exploring by what `explore` makes of the strategy played, their
counterfactual values combined. -/
noncomputable def
  outcome
    (extensive : Extensive I)
    (explore   : Strategy I → Strategy I)
  :
    Sampler I
  :=
    fun strategy =>
      Simplex.total fun player => (extensive.game.outcome (explore strategy) strategy player).map Prod.fst

/-- Outcome sampling estimates the flow: unbiased, and under perfect recall within the reward bound over `floor`,
the least chance the exploration has of any history of a player. -/
theorem
  samples_outcome
    (extensive : Extensive I)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    {explore   : Strategy I → Strategy I}
    {floor     : ℝ}
    (positive  : 0 < floor)
    (unit      : floor ≤ 1)
    (explores  : ∀ strategy info a, floor ≤ (explore strategy).reach (⟨info, a⟩ :: extensive.past info))
  :
    extensive.Samples (bound / floor) (extensive.outcome explore)
  where
    mean_eq_flow strategy :=
      extensive.mean_total_fst strategy _ fun player =>
        Game.outcome_unbiased
          (fun info a => left_ne_zero_of_mul
            (((explore strategy).reach_cons ⟨info, a⟩ _ ▸ positive.trans_le (explores strategy info a)).ne'))
          strategy player extensive.game
    abs_le strategy _ drawn :=
      extensive.abs_total_fst_le _
        (fun player draw inner => by
          simpa [
            Strategy.reach_nil,
            div_eq_mul_inv
          ] using Game.outcome_draws strategy player bound positive (explores strategy) extensive.game (fun _ => [])
            bounded extensive.recalled ((one_le_div positive).mpr (by simpa [Strategy.reach_nil] using unit))
            draw inner)
        drawn

end Extensive
