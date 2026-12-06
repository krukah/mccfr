import Mccfr.Normal.Reward.Convergence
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
    (comparators : Fin 2 → Strategy (Turn Row Col))
    (strategy    : Strategy (Turn Row Col))
  :
    reward.extensive.gains comparators strategy =
    reward.expected      (Turn.policy Turn.rows (comparators 0)) (Turn.policy Turn.cols strategy) +
    reward.flip.expected (Turn.policy Turn.cols (comparators 1)) (Turn.policy Turn.rows strategy)
  :=
    by
    have rows : ∀ deviation : Strategy (Turn Row Col),
      Turn.policy Turn.rows (deviation.splice strategy 0) = Turn.policy Turn.rows deviation ∧
      Turn.policy Turn.cols (deviation.splice strategy 0) = Turn.policy Turn.cols strategy  := by
      intro deviation
      simp [
        Turn.policy,
        Strategy.splice,
        Turn.player_row,
        Turn.player_col
      ]
    have cols : ∀ deviation : Strategy (Turn Row Col),
      Turn.policy Turn.rows (deviation.splice strategy 1) = Turn.policy Turn.rows strategy  ∧
      Turn.policy Turn.cols (deviation.splice strategy 1) = Turn.policy Turn.cols deviation := by
      intro deviation
      simp [
        Turn.policy,
        Strategy.splice,
        Turn.player_row,
        Turn.player_col
      ]
    rw [
      Extensive.gains,
      Fin.sum_univ_two,
      Extensive.gain,
      Extensive.gain,
      game_extensive,
      value_game,
      value_game,
      value_game_one,
      value_game_one,
      (rows (comparators 0)).1,
      (rows (comparators 0)).2,
      (cols (comparators 1)).1,
      (cols (comparators 1)).2,
      expected_flip reward (Turn.policy Turn.rows strategy) (Turn.policy Turn.cols strategy)
    ]
    ring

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
    refine ⟨fun nash h v => ?_, fun nash comparators => ?_⟩
    · have bound := nash fun player =>
        if player = 0
        then Function.update strategy Turn.row (h.map Turn.rows)
        else Function.update strategy Turn.col (v.map Turn.cols)
      rw [gains_extensive] at bound
      simpa [
        Turn.policy,
        Simplex.map_symm_map
      ] using bound
    · rw [gains_extensive]
      exact nash _ _

end Normal.Reward
