import Mccfr.Extensive.CfrPlus
import Mccfr.Regret.Plus
import Mccfr.Extensive.Accumulates.Nash
namespace Extensive

variable
  [Info I E P]
  [Fintype I]
  (extensive : Extensive I)
  {bound     : ℝ}
  {weights   : ℕ → ℝ}

/-- CFR+ under non-decreasing weights: no fixed deviation's weighted gain exceeds the last weight times the player's
Blackwell bound. -/
theorem
  sum_mul_deviationGain_cfrPlus_le
    (comparator : Strategy I)
    (player     : P)
    (bounded    : extensive.game.Bounded bound)
    (monotone   : Monotone weights)
    (semipos    : 0 ≤ weights 0)
    (epochs     : ℕ)
  :
    ∑ t ∈ Finset.range epochs,
      weights t * extensive.deviationGain comparator player (extensive.cfrPlus weights t).currentStrategy ≤
    weights (epochs - 1) * blackwell I bound epochs player
  :=
    by
    have spread  := fun info t =>
      extensive.diam_range_counterfactualTable_le (extensive.cfrPlus weights t).currentStrategy bounded info
    have matched := fun info =>
      Regret.matchedPlus_of_eq_matching (fun t => (extensive.cfrPlus weights t).regret info) rfl (fun _ => rfl)
        fun _ => rfl
    exact extensive.sum_mul_deviationGain_le_mul_blackwell comparator player _ weights epochs bounded
      (semipos.trans (monotone (Nat.zero_le (epochs - 1)))) epochs
      fun info a =>
        Regret.cumulativeRegret_smul_le_of_matchedPlus _ _ (matched info) monotone semipos (spread info) epochs a

/-- CFR+ converges under any non-decreasing positive weights on the average: the weighted average strategy is Nash
up to the last weight times the players' regret bounds, over the total weight. This is [Brown & Sandholm 2019a],
Theorem 1, with simultaneous updates. -/
theorem
  isNash_averageStrategy_cfrPlus
    (heads    : HeadsUp P)
    (zerosum  : extensive.game.Zerosum)
    (bounded  : extensive.game.Bounded bound)
    (monotone : Monotone weights)
    (positive : 0 < weights 0)
    (epochs   : ℕ)
    [NeZero epochs]
  :
    extensive.IsNash
      (weights (epochs - 1) * summedBlackwell I bound epochs / ∑ t ∈ Finset.range epochs, weights t)
      (extensive.cfrPlus weights epochs).averageStrategy
  :=
    by
    have total := Finset.sum_pos
      (fun t (_ : t ∈ Finset.range epochs) => positive.trans_le (monotone (Nat.zero_le t)))
      (Finset.nonempty_range_iff.mpr (NeZero.ne epochs))
    rw [
      summedBlackwell,
      Finset.mul_sum
    ]
    exact isNash_averageStrategy_of_accumulatesWeighted heads zerosum
      (fun info =>
        (Finset.sum_range_induction _ (fun t => (extensive.cfrPlus weights t).weight info) rfl _ fun _ _ => rfl).symm)
      (fun t => positive.le.trans (monotone (Nat.zero_le t)))
      total
      (fun player => weights (epochs - 1) * blackwell I bound epochs player)
      (fun comparator player =>
        extensive.sum_mul_deviationGain_cfrPlus_le comparator player bounded monotone positive.le epochs)

/-- CFR+ converges with the uniform average, at vanilla CFR's rate: the average strategy is Nash up to the players'
regret bounds over `epochs`, by [Tammelin et al. 2015], Theorem 1, at every infoset. -/
theorem
  isNash_averageStrategy_cfrPlus_uniform
    (heads   : HeadsUp P)
    (zerosum : extensive.game.Zerosum)
    (bounded : extensive.game.Bounded bound)
    (epochs  : ℕ)
    [NeZero epochs]
  :
    extensive.IsNash (summedBlackwell I bound epochs / epochs) (extensive.cfrPlus (fun _ => 1) epochs).averageStrategy
  :=
    by
    simpa using extensive.isNash_averageStrategy_cfrPlus heads zerosum bounded monotone_const zero_lt_one epochs

/-- CFR+ converges with the linear average, epoch `t` weighted `t + 1`: the average strategy is Nash up to twice
the players' regret bounds over `epochs + 1`. This is [Tammelin et al. 2015], Theorem 3, with simultaneous
updates. -/
theorem
  isNash_averageStrategy_cfrPlus_linear
    (heads   : HeadsUp P)
    (zerosum : extensive.game.Zerosum)
    (bounded : extensive.game.Bounded bound)
    (epochs  : ℕ)
    [NeZero epochs]
  :
    extensive.IsNash
      (2 * summedBlackwell I bound epochs / (epochs + 1))
      (extensive.cfrPlus (fun t => t + 1) epochs).averageStrategy
  :=
    by
    have nashed :=
      extensive.isNash_averageStrategy_cfrPlus heads zerosum bounded (Nat.mono_cast.add_const (1 : ℝ)) (by simp) epochs
    simpa [
      sum_range_add_one,
      Nat.cast_pred (NeZero.pos epochs),
      div_div_eq_mul_div,
      mul_div_mul_left,
      NeZero.ne epochs,
      mul_left_comm (2 : ℝ),
      mul_comm _ (2 : ℝ)
    ] using nashed

end Extensive
