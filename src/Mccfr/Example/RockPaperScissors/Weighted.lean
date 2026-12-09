import Mccfr.Example.RockPaperScissors
namespace Example.RockPaperScissors.Weighted

/-- Rock-paper-scissors where a win involving scissors pays two, and any other win pays one. -/
def
  reward
  :
    Normal.Reward (Fin 3) (Fin 3)
  :=
    fun row col =>
      (if row = 2 then 2 else if col = 2 then 2 else 1) *
      RockPaperScissors.reward row col

/-- Rock and paper two times in five each, scissors one time in five. -/
noncomputable def
  equilibrium
  :
    Simplex (Fin 3)
  :=
    Simplex.mk
      (fun throw => if throw = 2 then 5⁻¹ else 2 / 5)
      (fun _ => by positivity)
      (by
        simp [Fin.sum_univ_three]
        ring)

theorem
  density_equilibrium
    (throw : Fin 3)
  :
    equilibrium.density throw = if throw = 2 then 5⁻¹ else 2 / 5
  :=
    congrFun (Simplex.density_mk _ _ _) throw

/-- The row player's reward, throw by throw. -/
theorem
  expected_reward
    (row : Simplex (Fin 3))
    (col : Simplex (Fin 3))
  :
    reward.expected row col =
    row.density 0 * (2 * col.density 2 - col.density 1) +
    row.density 1 * (col.density 0 - 2 * col.density 2) +
    row.density 2 * (2 * col.density 1 - 2 * col.density 0)
  :=
    by
    simp [
      Normal.Reward.expected,
      dotProduct,
      Matrix.mulVec,
      Fin.sum_univ_three,
      reward,
      RockPaperScissors.reward
    ]
    ring

/-- Each player's reward is the other's, negated: the game is symmetric. -/
theorem
  expected_comm
    (row : Simplex (Fin 3))
    (col : Simplex (Fin 3))
  :
    reward.expected col row = -reward.expected row col
  :=
    by
    rw [
      expected_reward,
      expected_reward
    ]
    ring

/-- A simplex that no pure throw beats is the equilibrium. -/
theorem
  eq_equilibrium
    (simplex : Simplex (Fin 3))
    (each    : ∀ j, 0 ≤ reward.expected simplex (Simplex.pure j))
  :
    simplex = equilibrium
  :=
    by
    have zero  := each 0
    have one   := each 1
    have two   := each 2
    have total := (Fin.sum_univ_three _).symm.trans simplex.sum_density
    simp [
      expected_reward,
      Simplex.density_pure
    ] at zero one two
    obtain ⟨rock, paper, fifth⟩ :
        equilibrium.density 0 = 2 / 5 ∧
        equilibrium.density 1 = 2 / 5 ∧
        equilibrium.density 2 = 5⁻¹ :=
      by simp [density_equilibrium]
    exact Simplex.eq_of_density_eq (funext fun
      | 0 => by linarith
      | 1 => by linarith
      | 2 => by linarith)

/-- Weighted rock-paper-scissors' unique Nash equilibrium is the equilibrium played by both. -/
theorem
  isNash_iff
    (row : Simplex (Fin 3))
    (col : Simplex (Fin 3))
  :
    reward.IsNash 0 row col ↔ row = equilibrium ∧ col = equilibrium
  :=
    by
    refine ⟨fun nash => ⟨eq_equilibrium row fun j => ?_, eq_equilibrium col fun i => ?_⟩, fun played row' col' => ?_⟩
    · linarith [
        nash col (Simplex.pure j),
        Normal.Reward.expected_flip reward row (Simplex.pure j),
        expected_comm col col
      ]
    · linarith [
        nash (Simplex.pure i) row,
        Normal.Reward.expected_flip reward row row,
        expected_comm row row,
        expected_comm col (Simplex.pure i)
      ]
    rw [
      Normal.Reward.expected_flip,
      played.1,
      played.2
    ]
    simp [
      expected_reward,
      density_equilibrium
    ]
    linarith

end Example.RockPaperScissors.Weighted
