import Mccfr.Strategy.DotProduct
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

/-- One infoset's share of the weighted regret stays below the last weight times its Blackwell bound. -/
theorem
  reach_mul_cumRegret_smul_le
    (extensive  : Extensive I)
    (comparator : Strategy I)
    {bound      : ℝ}
    (bounded    : extensive.game.Bounded bound)
    {weights    : ℕ → ℝ}
    (monotone   : Monotone weights)
    (semipos    : 0 ≤ weights 0)
    (info       : I)
    (epochs     : ℕ)
  :
    comparator.reach (extensive.past info) *
    (comparator info).density ⬝ᵥ
    Regret.cumRegret
      (fun t => extensive.plusPlayed weights t info)
      (fun t => weights t • extensive.flow (extensive.plusPlayed weights t) info)
      epochs ≤
    weights (epochs - 1) * Regret.blackwell (Menu info) (2 * bound) epochs
  :=
    by
    have spread  := fun t => extensive.diam_range_flow_le (extensive.plusPlayed weights t) bounded info
    have heavy   := semipos.trans (monotone (Nat.zero_le (epochs - 1)))
    have capped  := Regret.blackwell_nonneg (E := Menu info) (Metric.diam_nonneg.trans (spread 0)) epochs
    have matched := extensive.matchedPlus_current weights info
    exact comparator.reach_mul_dotProduct_le_of_forall_le (extensive.past info) info (mul_nonneg heavy capped) fun a =>
      Regret.cumRegret_smul_le_of_matchedPlus _ _ matched monotone semipos spread epochs a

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
    rw [
      sum_mul_gain_eq_sum_cumRegret,
      blackwell,
      Finset.mul_sum
    ]
    exact Finset.sum_le_sum fun info _ =>
      extensive.reach_mul_cumRegret_smul_le comparator bounded monotone semipos info epochs

end Extensive
