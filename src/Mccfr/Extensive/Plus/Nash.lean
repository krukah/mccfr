import Mccfr.Extensive.Plus.Regret
import Mccfr.Extensive.Plus.Scaled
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
    exact isNash_average_of_scaled heads zerosum (extensive.scaled_plus weights epochs)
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

/-- The first `epochs` linear weights total `epochs (epochs + 1) / 2`. -/
theorem
  sum_range_add_one
    (epochs : ℕ)
  :
    ∑ t ∈ Finset.range epochs, ((t : ℝ) + 1) = epochs * (epochs + 1) / 2
  :=
    by
    induction epochs with
    | zero =>
      simp
    | succ epoch previous =>
      rw [
        Finset.sum_range_succ,
        previous
      ]
      push_cast
      ring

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
    have succeed : (epochs : ℝ) + 1 ≠ 0 := (Nat.cast_add_one_pos epochs).ne'
    have last    : ((epochs - 1 : ℕ) : ℝ) + 1 = epochs := by
      rw [
        ← Nat.cast_add_one,
          Nat.sub_add_cancel (NeZero.pos epochs)
      ]
    have rate    : ∀ total : ℝ, epochs * total / (epochs * (epochs + 1) / 2) = 2 * total / (epochs + 1) := by
      intro total
      rw [div_eq_div_iff (div_ne_zero (mul_ne_zero nonzero succeed) two_ne_zero) succeed]
      ring
    have nashed  :
        extensive.IsNash
          ((((epochs - 1 : ℕ) : ℝ) + 1) * (∑ player, blackwell I bound epochs player) /
           ∑ t ∈ Finset.range epochs, ((t : ℝ) + 1))
          (extensive.plus (fun t => t + 1) epochs).average :=
      extensive.isNash_average_plus heads zerosum bounded (Nat.mono_cast.add_const (1 : ℝ)) (by simp) epochs
    rw [
      sum_range_add_one,
      last,
      rate
    ] at nashed
    exact nashed

end Extensive
