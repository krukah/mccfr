import Mccfr.Extensive.CfrLinear
import Mccfr.Regret.Linear
import Mccfr.Extensive.Accumulates.Nash
namespace Extensive

variable
  [Info I E P]
  [Fintype I]
  (extensive : Extensive I)
  {bound     : ℝ}

/-- Linear CFR: no fixed deviation's weighted gain exceeds the root of the squared weights times the player's
one-epoch Blackwell bound. -/
theorem
  sum_mul_deviationGain_cfrLinear_le
    (comparator : Strategy I)
    (player     : P)
    (bounded    : extensive.game.Bounded bound)
    (weights    : ℕ → ℝ)
    (epochs     : ℕ)
  :
    ∑ t ∈ Finset.range epochs,
      weights t * extensive.deviationGain comparator player (extensive.cfrLinear weights t).currentStrategy ≤
    √(∑ t ∈ Finset.range epochs, weights t ^ 2) * blackwell I bound 1 player
  :=
    by
    have spread  := fun info t =>
      extensive.diam_range_counterfactualTable_le (extensive.cfrLinear weights t).currentStrategy bounded info
    have matched := fun info =>
      Regret.matched_of_eq_matching (fun t => (extensive.cfrLinear weights t).regret info) rfl (fun _ => rfl)
        fun _ => rfl
    exact extensive.sum_mul_deviationGain_le_mul_blackwell comparator player _ weights epochs bounded
      (Real.sqrt_nonneg _) 1
      fun info a => Regret.cumulativeRegret_smul_le _ _ weights (matched info) (spread info) epochs a

/-- Linear CFR converges under any non-negative weights of positive total: the weighted average strategy is Nash up
to the root of the squared weights times the players' one-epoch regret bounds, over the total weight. At weights
`t + 1` this is Linear CFR of [Brown & Sandholm 2019a], whose bound is `2 / √3` times vanilla CFR's. -/
theorem
  isNash_averageStrategy_cfrLinear
    (heads    : HeadsUp P)
    (zerosum  : extensive.game.Zerosum)
    (bounded  : extensive.game.Bounded bound)
    {weights  : ℕ → ℝ}
    (semipos  : 0 ≤ weights)
    (epochs   : ℕ)
    (positive : 0 < ∑ t ∈ Finset.range epochs, weights t)
  :
    extensive.IsNash
      (√(∑ t ∈ Finset.range epochs, weights t ^ 2) * summedBlackwell I bound 1 / ∑ t ∈ Finset.range epochs, weights t)
      (extensive.cfrLinear weights epochs).averageStrategy
  :=
    by
    rw [
      summedBlackwell,
      Finset.mul_sum
    ]
    exact isNash_averageStrategy_of_accumulatesWeighted heads zerosum
      (fun info =>
        (Finset.sum_range_induction _ (fun t => (extensive.cfrLinear weights t).weight info) rfl _ fun _ _ => rfl).symm)
      semipos positive
      (fun player => √(∑ t ∈ Finset.range epochs, weights t ^ 2) * blackwell I bound 1 player)
      (fun comparator player => extensive.sum_mul_deviationGain_cfrLinear_le comparator player bounded weights epochs)

/-- Linear CFR converges [Brown & Sandholm 2019a], epoch `t` weighted `t + 1` in regret and average: the average
strategy is Nash up to `√(epochs (epochs + 1) (2 epochs + 1) / 6)` times the players' one-epoch regret bounds, over
`epochs (epochs + 1) / 2`. -/
theorem
  isNash_averageStrategy_cfrLinear_succ
    (heads   : HeadsUp P)
    (zerosum : extensive.game.Zerosum)
    (bounded : extensive.game.Bounded bound)
    (epochs  : ℕ)
    [NeZero epochs]
  :
    extensive.IsNash
      (√(epochs * (epochs + 1) * (2 * epochs + 1) / 6) * summedBlackwell I bound 1 / (epochs * (epochs + 1) / 2))
      (extensive.cfrLinear (fun t => t + 1) epochs).averageStrategy
  :=
    by
    have nashed :=
      extensive.isNash_averageStrategy_cfrLinear heads zerosum bounded (fun t => (Nat.cast_add_one_pos t).le) epochs
        (Finset.sum_pos (fun t _ => Nat.cast_add_one_pos t) (Finset.nonempty_range_iff.mpr (NeZero.ne epochs)))
    simpa only [
      sum_range_add_one_sq,
      sum_range_add_one
    ] using nashed

end Extensive
