import Mccfr.Extensive.Bounded
import Mccfr.Extensive.Blackwell.Gain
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
    have spread := fun info t => extensive.diam_range_flow_le (extensive.linearPlayed weights t) bounded info
    exact extensive.sum_mul_gain_le_mul_blackwell comparator player _ weights epochs bounded (Real.sqrt_nonneg _) 1
      fun info a => Regret.cumRegret_smul_le _ _ weights (extensive.matched_linear weights info) (spread info) epochs a

end Extensive
