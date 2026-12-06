import Mccfr.Normal.Reward.Game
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

/-- The tree pays the column player what the matrix does: zero-sum, so the row player's value, negated. -/
theorem
  value_game_one
    (reward   : Reward Row Col)
    (strategy : Strategy (Turn Row Col))
  :
    reward.game.value strategy 1 =
    reward.flip.expected (Turn.policy Turn.cols strategy) (Turn.policy Turn.rows strategy)
  :=
    by
    have balance := Game.sum_value_eq_zero strategy reward.game (zerosum_game reward)
    rw [
      Fin.sum_univ_two,
      value_game
    ] at balance
    rw [expected_flip]
    linarith

/-- The two players' Blackwell bounds: one over the rows, one over the columns. -/
theorem
  sum_blackwell
    (bound  : ℝ)
    (epochs : ℕ)
  :
    Extensive.blackwell (Turn Row Col) bound epochs 0 +
    Extensive.blackwell (Turn Row Col) bound epochs 1 =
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
    simp only [
      average,
      solve
    ]
    rw [
      ← policy_average,
      ← policy_average
    ]
    intro row col
    have nash := reward.extensive.isNash_average
      (Fintype.card_fin 2)
      (zerosum_game reward)
      (bounded_game bounded)
      epochs
    have deviated := nash fun player =>
      if player = 0
      then Function.update (reward.extensive.solve epochs).average Turn.row (row.map Turn.rows)
      else Function.update (reward.extensive.solve epochs).average Turn.col (col.map Turn.cols)
    simp only [
      Extensive.gain,
      Fin.isValue,
      game_extensive,
      Fin.sum_univ_two,
      ↓reduceIte,
      value_game,
      Turn.policy,
      Strategy.splice,
      Turn.player_row,
      Function.update_self,
      Simplex.map_symm_map,
      Turn.player_col,
      one_ne_zero,
      value_game_one,
      zero_ne_one,
      expected_flip
    ] at deviated
    rw [sum_blackwell] at deviated
    simp only [
      Turn.policy,
      expected_flip
    ]
    linarith

end Normal.Reward
