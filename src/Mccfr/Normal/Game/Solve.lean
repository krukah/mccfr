import Mccfr.Normal.Game.Form
import Mccfr.Extensive.Weighted.Average
namespace Normal.Game

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]
  [Nonempty Row]
  [Nonempty Col]

/-- Simultaneous regret-matching self-play: each epoch's mixed strategies, as vanilla CFR plays them on the tree.
Rust: `Solver::solve`. -/
noncomputable def
  solve
    (game  : Game Row Col)
    (epoch : ℕ)
  :
    Simplex Row × Simplex Col
  :=
    (Turn.rowPolicy (game.extensive.played epoch),
     Turn.colPolicy (game.extensive.played epoch))

/-- Neither player has moved before its infoset, so every epoch reaches it. -/
theorem
  reach_past_extensive
    (game     : Game Row Col)
    (strategy : Strategy (Turn Row Col))
    (turn     : Turn Row Col)
  :
    strategy.reach (game.extensive.past turn) = 1
  :=
    strategy.reach_nil

/-- The average strategy's row policy is the uniform mean of the epochs' row policies. -/
theorem
  density_rowPolicy_average
    (game   : Game Row Col)
    (epochs : ℕ)
    [NeZero epochs]
    (row    : Row)
  :
    (Turn.rowPolicy (game.extensive.solve epochs).average).density row =
    (Finset.range epochs).expect fun t => (game.solve t).1.density row
  :=
    by
    have scaled := Extensive.average_density_mul_sum (game.extensive.weighted_solve epochs) Turn.row (Turn.rows row)
    simp only [
      reach_past_extensive,
      one_mul,
      Finset.sum_const,
      Finset.card_range,
      nsmul_eq_mul,
      mul_one
    ] at scaled
    rw [
      Finset.expect_eq_sum_div_card,
      Finset.card_range,
      eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne epochs))
    ]
    simpa [
      solve,
      Turn.rowPolicy,
      Simplex.density_map_equiv
    ] using scaled

/-- The average strategy's column policy is the uniform mean of the epochs' column policies. -/
theorem
  density_colPolicy_average
    (game   : Game Row Col)
    (epochs : ℕ)
    [NeZero epochs]
    (col    : Col)
  :
    (Turn.colPolicy (game.extensive.solve epochs).average).density col =
    (Finset.range epochs).expect fun t => (game.solve t).2.density col
  :=
    by
    have scaled := Extensive.average_density_mul_sum (game.extensive.weighted_solve epochs) Turn.col (Turn.cols col)
    simp only [
      reach_past_extensive,
      one_mul,
      Finset.sum_const,
      Finset.card_range,
      nsmul_eq_mul,
      mul_one
    ] at scaled
    rw [
      Finset.expect_eq_sum_div_card,
      Finset.card_range,
      eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne epochs))
    ]
    simpa [
      solve,
      Turn.colPolicy,
      Simplex.density_map_equiv
    ] using scaled

end Normal.Game
