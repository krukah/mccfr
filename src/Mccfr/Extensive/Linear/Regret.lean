import Mccfr.Strategy.DotProduct
import Mccfr.Extensive.Bounded
import Mccfr.Extensive.Blackwell
import Mccfr.Extensive.Cumulative
import Mccfr.Extensive.Linear.Matched
import Mccfr.Regret.Linear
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

/-- One infoset's share of the weighted regret stays below the root of the squared weights times its one-epoch
Blackwell bound. -/
theorem
  reach_mul_cumRegret_smul_le_sqrt
    (extensive  : Extensive I)
    (comparator : Strategy I)
    {bound      : ℝ}
    (bounded    : extensive.game.Bounded bound)
    (weights    : ℕ → ℝ)
    (info       : I)
    (epochs     : ℕ)
  :
    comparator.reach (extensive.past info) *
    (comparator info).density ⬝ᵥ
    Regret.cumRegret
      (fun t => extensive.linearPlayed weights t info)
      (fun t => weights t • extensive.flow (extensive.linearPlayed weights t) info)
      epochs ≤
    √(∑ t ∈ Finset.range epochs, weights t ^ 2) * Regret.blackwell (Menu info) (2 * bound) 1
  :=
    by
    have spread  := fun t => extensive.diam_range_flow_le (extensive.linearPlayed weights t) bounded info
    have semipos := Regret.blackwell_nonneg (E := Menu info) (Metric.diam_nonneg.trans (spread 0)) 1
    have matched := extensive.matched_linear weights info
    exact comparator.reach_mul_dotProduct_le_of_forall_le (extensive.past info) info
      (mul_nonneg (Real.sqrt_nonneg _) semipos) fun a =>
      Regret.cumRegret_smul_le _ _ weights matched spread epochs a

/-- Linear CFR: no fixed deviation's weighted gain exceeds the root of the squared weights times the player's
one-epoch Blackwell bound. -/
theorem
  sum_mul_gain_linearPlayed_le
    [Fintype I]
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (player     : P)
    {bound      : ℝ}
    (bounded    : extensive.game.Bounded bound)
    (weights    : ℕ → ℝ)
    (epochs     : ℕ)
  :
    ∑ t ∈ Finset.range epochs, weights t * extensive.gain comparator player (extensive.linearPlayed weights t) ≤
    √(∑ t ∈ Finset.range epochs, weights t ^ 2) * blackwell I bound 1 player
  :=
    by
    rw [
      sum_mul_gain_eq_sum_cumRegret,
      blackwell,
      Finset.mul_sum
    ]
    exact Finset.sum_le_sum fun info _ =>
      extensive.reach_mul_cumRegret_smul_le_sqrt comparator bounded weights info epochs

end Extensive
