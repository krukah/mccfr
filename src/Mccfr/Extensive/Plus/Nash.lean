import Mccfr.Extensive.Scaled.Linear
import Mccfr.Extensive.Bounded
import Mccfr.Extensive.Blackwell.Gain
import Mccfr.Extensive.Plus
import Mccfr.Regret.Plus
import Mccfr.Regret.MatchedPlus
import Mccfr.Extensive.Weighted.Nash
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

/-- CFR+ under non-decreasing weights: no fixed deviation's weighted gain exceeds the last weight times the player's
Blackwell bound. -/
theorem
  sum_mul_gain_plusPlayed_le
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
    have spread  := fun info t => extensive.diam_range_flow_le (extensive.plusPlayed weights t) bounded info
    have matched := fun info =>
      Regret.matchedPlus_of_eq_current (fun t => (extensive.plus weights t).regret info) rfl (fun _ => rfl) fun _ => rfl
    exact extensive.sum_mul_gain_le_mul_blackwell comparator player _ weights epochs bounded
      (semipos.trans (monotone (Nat.zero_le (epochs - 1)))) epochs
      fun info a => Regret.cumRegret_smul_le_of_matchedPlus _ _ (matched info) monotone semipos (spread info) epochs a

/-- CFR+ converges under any non-decreasing positive weights on the average: the weighted average strategy is Nash
up to the last weight times the players' regret bounds, over the total weight. This is [Brown & Sandholm 2019a],
Theorem 1, with simultaneous updates. -/
theorem
  isNash_average_plus
    (extensive : Extensive I)
    {bound     : ℝ}
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    {weights   : ℕ → ℝ}
    (monotone  : Monotone weights)
    (positive  : 0 < weights 0)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    extensive.IsNash
      (weights (epochs - 1) * (∑ player, blackwell I bound epochs player) / ∑ t ∈ Finset.range epochs, weights t)
      (extensive.plus weights epochs).average
  :=
    by
    have total := Finset.sum_pos
      (fun t (_ : t ∈ Finset.range epochs) => positive.trans_le (monotone (Nat.zero_le t)))
      (Finset.nonempty_range_iff.mpr (NeZero.ne epochs))
    rw [Finset.mul_sum]
    exact isNash_average_of_scaled heads zerosum
      (fun info =>
        (Finset.sum_range_induction _ (fun t => (extensive.plus weights t).weight info) rfl _ fun _ _ => rfl).symm)
      (fun t => positive.le.trans (monotone (Nat.zero_le t)))
      total
      (fun player => weights (epochs - 1) * blackwell I bound epochs player)
      (fun comparator player =>
        extensive.sum_mul_gain_plusPlayed_le comparator player bounded monotone positive.le epochs)

/-- CFR+ converges with the uniform average, at vanilla CFR's rate: the average strategy is Nash up to the players'
regret bounds over `epochs`, by [Tammelin et al. 2015], Theorem 1, at every infoset. -/
theorem
  isNash_average_plus_uniform
    (extensive : Extensive I)
    {bound     : ℝ}
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    extensive.IsNash
      ((∑ player, blackwell I bound epochs player) / epochs)
      (extensive.plus (fun _ => 1) epochs).average
  :=
    by
    simpa using extensive.isNash_average_plus heads zerosum bounded monotone_const zero_lt_one epochs


/-- CFR+ converges with the linear average, epoch `t` weighted `t + 1`: the average strategy is Nash up to twice
the players' regret bounds over `epochs + 1`. This is [Tammelin et al. 2015], Theorem 3, with simultaneous
updates. -/
theorem
  isNash_average_plus_linear
    (extensive : Extensive I)
    {bound     : ℝ}
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    extensive.IsNash
      (2 * (∑ player, blackwell I bound epochs player) / (epochs + 1))
      (extensive.plus (fun t => t + 1) epochs).average
  :=
    by
    have nonzero : (epochs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne epochs)
    have nashed  :=
      extensive.isNash_average_plus heads zerosum bounded (Nat.mono_cast.add_const (1 : ℝ)) (by simp) epochs
    rw [
      sum_range_add_one,
      Nat.cast_pred (NeZero.pos epochs),
      sub_add_cancel,
      div_div_eq_mul_div,
      mul_assoc,
      mul_div_mul_left _ _ nonzero,
      mul_comm _ (2 : ℝ)
    ] at nashed
    exact nashed

end Extensive
