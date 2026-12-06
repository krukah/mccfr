import Mccfr.Normal.Turn
import Mccfr.Normal.Reward.Bounded
import Mccfr.Normal.Reward.Expected
import Mccfr.Normal.Reward.Flip
import Mccfr.Extensive
import Mccfr.Game.Zerosum
import Mccfr.Game.Counterfactual.Bounded
import Mccfr.Strategy.Splice
namespace Normal.Reward

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]
  [Nonempty Row]
  [Nonempty Col]

/-- Player 0 is paid `amount`, player 1 pays it. -/
def
  paid
    (amount : ℝ)
    (player : Turn Row Col)
  :
    ℝ
  :=
    if player = Turn.row
    then amount
    else -amount

/-- The matrix game as a tree: the row player picks a row, then the column player picks a column without seeing it. -/
noncomputable def
  game
    (reward : Reward Row Col)
  :
    Game (Turn Row Col)
  :=
    .move Turn.row fun a =>
    .move Turn.col fun b =>
    .leaf (paid (reward (Turn.rows.symm a) (Turn.cols.symm b)))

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
        paid,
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
    fun _ _ player => by
      rw [paid]
      split_ifs
      · exact bounded _ _
      · rw [abs_neg]
        exact bounded _ _

/-- The tree pays the row player what the matrix does, against each player's mixed strategy. -/
theorem
  value_game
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
      paid,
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

end Normal.Reward
