import Mccfr.Extensive.Bounded
import Mccfr.Extensive.Blackwell
import Mccfr.Extensive.Cumulative
import Mccfr.Extensive.Plus.Matched
import Mccfr.Regret.Plus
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

/-- CFR+ under non-decreasing weights: no fixed deviation's weighted gain exceeds the last weight times the player's
Blackwell bound. -/
theorem
  sum_mul_gain_plusPlayed_le
    [Fintype I]
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (player     : P)
    {bound      : ℝ}
    (bounded    : extensive.game.Bounded bound)
    {weights    : ℕ → ℝ}
    (monotone   : Monotone weights)
    (semipos    : 0 ≤ weights 0)
    (epochs     : ℕ)
  :
    ∑ t ∈ Finset.range epochs, weights t * extensive.gain comparator player (extensive.plusPlayed weights t) ≤
    weights (epochs - 1) * blackwell I bound epochs player
  :=
    by
    have spread := fun info t => extensive.diam_range_flow_le (extensive.plusPlayed weights t) bounded info
    have heavy  := semipos.trans (monotone (Nat.zero_le (epochs - 1)))
    have capped := fun info =>
      Regret.blackwell_nonneg (E := Menu info) (Metric.diam_nonneg.trans (spread info 0)) epochs
    rw [
      blackwell,
      Finset.mul_sum
    ]
    exact extensive.sum_mul_gain_le_of_forall_cumRegret_le comparator player _ weights epochs
      (fun info => mul_nonneg heavy (capped info))
      fun info a => Regret.cumRegret_smul_le_of_matchedPlus _ _
        (extensive.matchedPlus_current weights info) monotone semipos (spread info) epochs a

end Extensive
