import Mccfr.Normal.Reward.Agree
import Mccfr.Normal.Reward.Average
import Mccfr.Normal.Reward.Nash
import Mccfr.Extensive.Weighted.Nash
namespace Normal.Reward

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]
  [Nonempty Row]
  [Nonempty Col]

/-- The two players' Blackwell bounds: one over the rows, one over the columns. -/
theorem
  sum_blackwell
    (bound  : ℝ)
    (epochs : ℕ)
  :
    Extensive.blackwell (Turn Row Col) bound epochs Turn.row +
    Extensive.blackwell (Turn Row Col) bound epochs Turn.col =
    Regret.blackwell Row (2 * bound) epochs +
    Regret.blackwell Col (2 * bound) epochs
  :=
    by
    simp [
      Extensive.blackwell,
      Regret.blackwell,
      Extensive.myturn,
      Finset.sum_filter,
      Turn.sum_turn,
      Turn.player_row,
      Turn.player_col,
      Turn.col_ne_row,
      Turn.col_ne_row.symm,
      Turn.card_menu Function.Embedding.inl Turn.menu_row,
      Turn.card_menu Function.Embedding.inr Turn.menu_col
    ]

/-- Self-play regret matching reaches Nash within `O(1 / √epochs)`, as no-regret play does in any matrix game
[Freund & Schapire 1999]: vanilla CFR on the matrix game's tree. -/
theorem
  isNash_solve
    (reward  : Reward Row Col)
    {bound   : ℝ}
    (bounded : reward.Bounded bound)
    (epochs  : ℕ)
    [NeZero epochs]
  :
    reward.IsNash
      ((Regret.blackwell Row (2 * bound) epochs +
        Regret.blackwell Col (2 * bound) epochs) / epochs)
      (reward.average epochs).1
      (reward.average epochs).2
  :=
    by
    have nash := reward.extensive.isNash_average
      Turn.headsUp
      (zerosum_game reward)
      (bounded_game bounded)
      epochs
    rw [
      Extensive.regretBound,
      Turn.sum_turn,
      sum_blackwell,
      isNash_extensive_iff,
      policy_average,
      policy_average
    ] at nash
    exact nash

end Normal.Reward
