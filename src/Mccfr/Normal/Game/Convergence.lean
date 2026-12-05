import Mccfr.Normal.Game.Form
import Mccfr.Normal.Game.Nash
import Mccfr.Extensive.Weighted.Nash
namespace Normal.Game

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]
  [Nonempty Row]
  [Nonempty Col]

/-- The tree pays the column player what the matrix does: zero-sum, so the row player's value, negated. -/
theorem
  value_form_one
    (game     : Game Row Col)
    (strategy : Strategy (Turn Row Col))
  :
    game.form.value strategy 1 = game.flip.expected (Turn.policy Turn.cols strategy) (Turn.policy Turn.rows strategy)
  :=
    by
    have balance := Form.sum_value_eq_zero strategy game.form (zerosum_form game)
    rw [
      Fin.sum_univ_two,
      value_form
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
    2 * bound * √(Fintype.card Row * epochs) +
    2 * bound * √(Fintype.card Col * epochs)
  :=
    by
    simp [
      Extensive.blackwell,
      Extensive.myturn,
      Finset.sum_filter,
      Turn.sum_turn,
      Turn.player_row,
      Turn.player_col,
      Turn.card_menu Function.Embedding.inl Turn.menu_row,
      Turn.card_menu Function.Embedding.inr Turn.menu_col
    ]

/-- Self-play regret matching reaches Nash within `O(1 / √epochs)`: vanilla CFR on the matrix game's tree. -/
theorem
  isNash_solve
    (game    : Game Row Col)
    {bound   : ℝ}
    (bounded : game.Bounded bound)
    (epochs  : ℕ)
    [NeZero epochs]
  :
    game.IsNash
      ((2 * bound * √(Fintype.card Row * epochs) +
        2 * bound * √(Fintype.card Col * epochs)) / epochs)
      (Turn.policy Turn.rows (game.extensive.solve epochs).average)
      (Turn.policy Turn.cols (game.extensive.solve epochs).average)
  :=
    by
    intro h v
    have nash := game.extensive.isNash_average (Fintype.card_fin 2) (zerosum_form game) (bounded_form bounded) epochs
    have deviated := nash fun player =>
      if player = 0
      then Function.update (game.extensive.solve epochs).average Turn.row (h.map Turn.rows)
      else Function.update (game.extensive.solve epochs).average Turn.col (v.map Turn.cols)
    simp only [
      Extensive.gain,
      Fin.isValue,
      game_extensive,
      Finset.sum_sub_distrib,
      Fin.sum_univ_two,
      ↓reduceIte,
      value_form,
      Turn.policy,
      Strategy.splice,
      Turn.player_row,
      Function.update_self,
      Simplex.map_symm_map,
      Turn.player_col,
      one_ne_zero,
      value_form_one,
      zero_ne_one,
      expected_flip,
      add_neg_cancel,
      sub_zero,
      add_neg_le_iff_le_add
    ] at deviated
    rw [sum_blackwell] at deviated
    simp only [
      Turn.policy,
      expected_flip
    ]
    linarith

end Normal.Game
