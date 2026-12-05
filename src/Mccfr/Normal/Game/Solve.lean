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
    (Turn.policy Turn.rows (game.extensive.played epoch),
     Turn.policy Turn.cols (game.extensive.played epoch))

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

/-- At either turn, the average strategy's policy is the uniform mean of the epochs' policies. -/
theorem
  density_policy_average
    {X      : Type*}
    {turn   : Turn Row Col}
    (game   : Game Row Col)
    (equiv  : X ≃ Menu turn)
    (epochs : ℕ)
    [NeZero epochs]
    (x      : X)
  :
    (Turn.policy equiv (game.extensive.solve epochs).average).density x =
    (Finset.range epochs).expect fun t => (Turn.policy equiv (game.extensive.played t)).density x
  :=
    by
    have scaled := Extensive.average_density_mul_sum (game.extensive.weighted_solve epochs) turn (equiv x)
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
      Turn.policy,
      Simplex.density_map_equiv
    ] using scaled

end Normal.Game
