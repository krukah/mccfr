import Mccfr.Extensive.Blackwell
import Mccfr.Extensive.Cumulative
import Mccfr.Game.Counterfactual.Bounded
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [Fintype I]
  [DecidableEq I]

/-- If every edge's weighted regret stays below `scale` times its infoset's Blackwell bound, no fixed deviation's
weighted gain exceeds `scale` times the player's: the last step of every regret headline. -/
theorem
  sum_mul_gain_le_mul_blackwell
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (player     : P)
    (strategies : ℕ → Strategy I)
    (weights    : ℕ → ℝ)
    (epochs     : ℕ)
    {bound      : ℝ}
    (bounded    : extensive.game.Bounded bound)
    {scale      : ℝ}
    (semipos    : 0 ≤ scale)
    (horizon    : ℕ)
    (below      : ∀ info a,
      Regret.cumRegret
        (fun t => strategies t info)
        (fun t => weights t • extensive.flow (strategies t) info)
        epochs a ≤
      scale * Regret.blackwell (Menu info) (2 * bound) horizon)
  :
    ∑ t ∈ Finset.range epochs, weights t * extensive.gain comparator player (strategies t) ≤
    scale * blackwell I bound horizon player
  :=
    by
    have doubled : 0 ≤ 2 * bound := by linarith [extensive.game.bound_nonneg player bounded]
    rw [
      blackwell,
      Finset.mul_sum
    ]
    exact extensive.sum_mul_gain_le_of_forall_cumRegret_le comparator player strategies weights epochs
      (fun info => mul_nonneg semipos (Regret.blackwell_nonneg (E := Menu info) doubled horizon)) below

end Extensive
