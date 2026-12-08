import Mccfr.Game.Paid
import Mccfr.Normal.Turn
import Mccfr.Normal.Reward.Bounded
import Mccfr.Normal.Reward.Flip
import Mccfr.Extensive
import Mccfr.Game.Zerosum
import Mccfr.Game.Counterfactual.Bounded
namespace Normal.Reward

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]
  [Nonempty Row]
  [Nonempty Col]

/-- The matrix game as a tree: the row player picks a row, then the column player picks a column without seeing it. -/
noncomputable def
  game
    (reward : Reward Row Col)
  :
    Game (Turn Row Col)
  :=
    .move Turn.row fun a =>
    .move Turn.col fun b =>
    .leaf (Game.paid Turn.row (reward (Turn.rows.symm a) (Turn.cols.symm b)))

/-- The tree with perfect recall: neither player has moved before its one infoset. -/
noncomputable def
  extensive
    (reward : Reward Row Col)
  :
    Extensive (Turn Row Col)
  where
    game     := reward.game
    past     := fun _ => []
    recalled := ⟨rfl, fun _ => ⟨Function.update_of_ne Turn.col_ne_row _ _, fun _ => trivial⟩⟩

theorem
  game_extensive
    (reward : Reward Row Col)
  :
    reward.extensive.game = reward.game
  :=
    rfl

theorem
  zerosum_game
    (reward : Reward Row Col)
  :
    reward.game.Zerosum
  :=
    fun _ _ => by
      simp [
        Game.Leaves,
        Game.paid,
        Turn.sum_turn,
        Turn.col_ne_row
      ]

theorem
  bounded_game
    {reward  : Reward Row Col}
    {bound   : ℝ}
    (bounded : reward.Bounded bound)
  :
    reward.game.Bounded bound
  :=
    fun _ _ player => (Game.abs_paid _ _ player).trans_le (bounded _ _)

/-- The tree pays the row player what the matrix does, against each player's mixed strategy. -/
theorem
  value_game_row
    (reward   : Reward Row Col)
    (strategy : Strategy (Turn Row Col))
  :
    reward.game.value strategy Turn.row =
    reward.expected (Turn.policy Turn.rows strategy) (Turn.policy Turn.cols strategy)
  :=
    by
    simp only [
      game,
      Game.value,
      Game.paid,
      ↓reduceIte,
      expected,
      Turn.policy,
      Simplex.density_map_equiv,
      Equiv.symm_symm,
      dotProduct,
      Matrix.mulVec,
      ← Equiv.sum_comp Turn.rows,
      ← Equiv.sum_comp Turn.cols,
      Equiv.symm_apply_apply,
      mul_comm
    ]

/-- The tree pays the column player what the matrix does: zero-sum, so the row player's value, negated. -/
theorem
  value_game_col
    (reward   : Reward Row Col)
    (strategy : Strategy (Turn Row Col))
  :
    reward.game.value strategy Turn.col =
    reward.flip.expected (Turn.policy Turn.cols strategy) (Turn.policy Turn.rows strategy)
  :=
    by
    have balance := Game.sum_value_eq_zero strategy reward.game (zerosum_game reward)
    rw [
      Turn.sum_turn,
      value_game_row
    ] at balance
    rw [expected_flip]
    linarith

end Normal.Reward
