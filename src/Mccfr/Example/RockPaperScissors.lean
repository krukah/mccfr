import Mccfr.Normal.Reward.Nash
import Mccfr.Simplex.Pure
import Mccfr.Simplex.Uniform
import Mccfr.Simplex.Density
namespace Example.RockPaperScissors

/-- Rock `0`, paper `1`, scissors `2`: each throw loses to the next, beats the one after and ties itself. -/
def
  reward
  :
    Normal.Reward (Fin 3) (Fin 3)
  :=
    fun row col =>
      if col = row
      then 0
      else
      if col = row + 1
      then -1
      else 1

/-- The row player's reward, throw by throw. -/
theorem
  expected_reward
    (row : Simplex (Fin 3))
    (col : Simplex (Fin 3))
  :
    reward.expected row col =
    row.density 0 * (col.density 2 - col.density 1) +
    row.density 1 * (col.density 0 - col.density 2) +
    row.density 2 * (col.density 1 - col.density 0)
  :=
    by
    simp [
      Normal.Reward.expected,
      dotProduct,
      Matrix.mulVec,
      Fin.sum_univ_three,
      reward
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

/-- A simplex that no pure throw beats weighs its throws equally, so it is uniform. -/
theorem
  eq_uniform
    (simplex : Simplex (Fin 3))
    (each    : ∀ j, 0 ≤ reward.expected simplex (Simplex.pure j))
  :
    simplex = Simplex.uniform
  :=
    by
    have zero  := each 0
    have one   := each 1
    have two   := each 2
    have total := (Fin.sum_univ_three _).symm.trans simplex.sum_density
    have third : ∀ i, (Simplex.uniform : Simplex (Fin 3)).density i = 3⁻¹ := by simp [Simplex.density_uniform]
    simp [
      expected_reward,
      Simplex.density_pure
    ] at zero one two
    exact Simplex.eq_of_density_eq (funext fun
      | 0 => by linarith [third 0]
      | 1 => by linarith [third 1]
      | 2 => by linarith [third 2])

/-- Rock-paper-scissors' unique Nash equilibrium is uniform play by both. -/
theorem
  isNash_iff
    (row : Simplex (Fin 3))
    (col : Simplex (Fin 3))
  :
    reward.IsNash 0 row col ↔ row = Simplex.uniform ∧ col = Simplex.uniform
  :=
    by
    refine ⟨fun nash => ⟨eq_uniform row fun j => ?_, eq_uniform col fun i => ?_⟩, fun uniform row' col' => ?_⟩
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
      uniform.1,
      uniform.2
    ]
    simp [
      expected_reward,
      Simplex.density_uniform
    ]
    linarith

end Example.RockPaperScissors
