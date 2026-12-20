import Mccfr.Extensive.Estimates
import Mccfr.Game.OutcomeSampling.DrawsConfined
import Mccfr.Game.OutcomeSampling.Unbiased
namespace Extensive

variable
  [Info I E P]
  (extensive : Extensive I)

/-- An exploration that gives every edge at least `chance`, as mixing with uniform play does, has at least
`chance ^ (depth + 1)` of every history, in a game whose players choose at most `depth` times before any infoset:
a `floor` for outcome sampling. -/
theorem
  pow_le_reach_cons_past
    (explore : Strategy I)
    {chance  : ℝ}
    (semipos : 0 ≤ chance)
    (unit    : chance ≤ 1)
    (dense   : ∀ info a, chance ≤ (explore info).density a)
    {depth   : ℕ}
    (shallow : ∀ info, (extensive.past info).length ≤ depth)
    (info    : I)
    (edge    : Menu info)
  :
    chance ^ (depth + 1) ≤ explore.reach (⟨info, edge⟩ :: extensive.past info)
  :=
    (pow_le_pow_of_le_one semipos unit (Nat.succ_le_succ (shallow info))).trans
      (explore.pow_length_le_reach semipos dense (⟨info, edge⟩ :: extensive.past info))

variable
  [DecidableEq E]

/-- One outcome-sampled walk per player, exploring by what `explore` makes of the strategy played, their
counterfactual values combined. -/
noncomputable def
  outcomeSampling
    (explore : Strategy I → Strategy I)
  :
    Sampler I
  :=
    fun strategy =>
      Simplex.total fun player => (extensive.game.outcomeSampling (explore strategy) strategy player).map Prod.fst

/-- Outcome sampling estimates the counterfactual table: unbiased, and under perfect recall within the reward bound over
`floor`, the least chance the exploration has of any history of a player. -/
theorem
  estimates_outcomeSampling
    {bound    : ℝ}
    (bounded  : extensive.game.Bounded bound)
    {explore  : Strategy I → Strategy I}
    {floor    : ℝ}
    (positive : 0 < floor)
    (unit     : floor ≤ 1)
    (explores : ∀ strategy info a, floor ≤ (explore strategy).reach (⟨info, a⟩ :: extensive.past info))
  :
    extensive.Estimates (bound / floor) (extensive.outcomeSampling explore)
  :=
    extensive.estimates_total _
      (fun strategy player => Game.outcomeSampling_unbiased
        (fun info a => left_ne_zero_of_mul
          (((explore strategy).reach_cons ⟨info, a⟩ _ ▸ positive.trans_le (explores strategy info a)).ne'))
        strategy player extensive.game)
      (fun strategy player draw inner => by
        simpa [
          Strategy.reach_nil,
          div_eq_mul_inv
        ] using Game.outcomeSampling_drawsConfined strategy player bound positive (explores strategy) extensive.game
          (fun _ => []) bounded extensive.recalled (by simpa [Strategy.reach_nil] using one_le_one_div positive unit)
          draw inner)

end Extensive
