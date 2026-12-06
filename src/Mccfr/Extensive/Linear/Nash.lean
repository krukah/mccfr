import Mccfr.Extensive.Linear.Regret
import Mccfr.Extensive.Linear.Scaled
import Mccfr.Extensive.Weighted.Nash
import Mccfr.Extensive.Plus.Nash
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

/-- Linear CFR converges under any non-negative weights of positive total: the weighted average strategy is Nash up
to the root of the squared weights times the players' one-epoch regret bounds, over the total weight. At weights
`t + 1` this is Linear CFR of [Brown & Sandholm 2019a], whose bound is `2 / √3` times vanilla CFR's. -/
theorem
  isNash_average_linear
    (extensive : Extensive I)
    {bound     : ℝ}
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    {weights   : ℕ → ℝ}
    (semipos   : 0 ≤ weights)
    (epochs    : ℕ)
    (positive  : 0 < ∑ t ∈ Finset.range epochs, weights t)
  :
    extensive.IsNash
      (√(∑ t ∈ Finset.range epochs, weights t ^ 2) * (∑ player, blackwell I bound 1 player) /
       ∑ t ∈ Finset.range epochs, weights t)
      (extensive.linear weights epochs).average
  :=
    by
    rw [Finset.mul_sum]
    exact isNash_average_of_scaled heads zerosum (extensive.scaled_linear weights epochs) semipos positive
      (fun player => √(∑ t ∈ Finset.range epochs, weights t ^ 2) * blackwell I bound 1 player)
      (fun comparator player => extensive.sum_mul_gain_linearPlayed_le comparator player bounded weights epochs)

/-- The first `epochs` squared linear weights total `epochs (epochs + 1) (2 epochs + 1) / 6`. -/
theorem
  sum_range_add_one_sq
    (epochs : ℕ)
  :
    ∑ t ∈ Finset.range epochs, ((t : ℝ) + 1) ^ 2 = (epochs : ℝ) * (epochs + 1) * (2 * epochs + 1) / 6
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

/-- Linear CFR converges [Brown & Sandholm 2019a], epoch `t` weighted `t + 1` in regret and average: the average
strategy is Nash up to `√(epochs (epochs + 1) (2 epochs + 1) / 6)` times the players' one-epoch regret bounds, over
`epochs (epochs + 1) / 2`. -/
theorem
  isNash_average_linear_succ
    (extensive : Extensive I)
    {bound     : ℝ}
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    extensive.IsNash
      (√(epochs * (epochs + 1) * (2 * epochs + 1) / 6) * (∑ player, blackwell I bound 1 player) /
       (epochs * (epochs + 1) / 2))
      (extensive.linear (fun t => t + 1) epochs).average
  :=
    by
    have positive : (0 : ℝ) < epochs * (epochs + 1) / 2 :=
      div_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos epochs)) (Nat.cast_add_one_pos epochs)) two_pos
    have nashed   :
        extensive.IsNash
          (√(∑ t ∈ Finset.range epochs, ((t : ℝ) + 1) ^ 2) * (∑ player, blackwell I bound 1 player) /
           ∑ t ∈ Finset.range epochs, ((t : ℝ) + 1))
          (extensive.linear (fun t => t + 1) epochs).average :=
      extensive.isNash_average_linear heads zerosum bounded (fun t => (Nat.cast_add_one_pos t).le) epochs
        ((sum_range_add_one epochs).symm ▸ positive)
    rw [
      sum_range_add_one_sq,
      sum_range_add_one
    ] at nashed
    exact nashed

end Extensive
