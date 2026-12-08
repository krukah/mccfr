import Mccfr.Normal.Reward.Game
import Mccfr.Extensive.Exploit
import Mccfr.Extensive.Weighted.Nash
import Mccfr.Normal.Reward.Nash
namespace Normal.Reward

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]
  [Nonempty Row]
  [Nonempty Col]

/-- What the two deviations gain in the tree is what their mixed strategies gain in the matrix. -/
theorem
  gains_extensive
    (reward      : Reward Row Col)
    (comparators : Turn Row Col → Strategy (Turn Row Col))
    (strategy    : Strategy (Turn Row Col))
  :
    reward.extensive.gains comparators strategy =
    reward.expected      (Turn.policy Turn.rows (comparators Turn.row)) (Turn.policy Turn.cols strategy) +
    reward.flip.expected (Turn.policy Turn.cols (comparators Turn.col)) (Turn.policy Turn.rows strategy)
  :=
    by
    rw [
      Extensive.gains,
      Turn.sum_turn,
      Extensive.gain,
      Extensive.gain,
      game_extensive,
      value_game_row,
      value_game_row,
      value_game_col,
      value_game_col,
      expected_flip reward (Turn.policy Turn.rows strategy) (Turn.policy Turn.cols strategy)
    ]
    simp [
      Turn.policy_splice,
      Turn.col_ne_row,
      Turn.col_ne_row.symm
    ]

/-- Nash in the extensive form agrees with Nash in the normal form: the tree's deviations are the matrix's. -/
theorem
  isNash_extensive_iff
    (reward   : Reward Row Col)
    (epsilon  : ℝ)
    (strategy : Strategy (Turn Row Col))
  :
    reward.extensive.IsNash epsilon strategy ↔
    reward.IsNash epsilon (Turn.policy Turn.rows strategy) (Turn.policy Turn.cols strategy)
  :=
    by
    refine ⟨fun nash row col => ?_, fun nash comparators => ?_⟩
    · have bound := nash fun player =>
        if player = Turn.row
        then Function.update strategy Turn.row (row.map Turn.rows)
        else Function.update strategy Turn.col (col.map Turn.cols)
      rw [gains_extensive] at bound
      simpa [
        Turn.policy,
        Simplex.map_symm_map,
        Turn.col_ne_row
      ] using bound
    · rw [gains_extensive]
      exact nash _ _

end Normal.Reward
