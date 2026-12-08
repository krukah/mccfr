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

/-- A simplex over three throws that weighs them equally is uniform. -/
theorem
  eq_uniform
    (simplex : Simplex (Fin 3))
    (first   : simplex.density 0 = simplex.density 1)
    (second  : simplex.density 1 = simplex.density 2)
  :
    simplex = Simplex.uniform
  :=
    by
    have total := simplex.sum_density
    rw [Fin.sum_univ_three] at total
    refine Simplex.eq_of_density_eq (funext (Fin.forall_fin_succ.mpr ⟨?_, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩))
    · simp [Simplex.density_uniform]
      linarith
    · simp [Simplex.density_uniform]
      linarith
    · simp [Simplex.density_uniform]
      linarith

/-- Against uniform play every throw earns nothing. -/
theorem
  expected_uniform
    (row : Simplex (Fin 3))
  :
    reward.expected row Simplex.uniform = 0 ∧
    reward.expected Simplex.uniform row = 0
  :=
    by
    simp only [
      expected_reward,
      Simplex.density_uniform
    ]
    refine ⟨?_, ?_⟩
    · ring
    · ring

/-- At equilibrium no pure throw beats the row player, so it weighs its throws equally. -/
theorem
  row_eq_uniform
    {row  : Simplex (Fin 3)}
    {col  : Simplex (Fin 3)}
    (nash : reward.IsNash 0 row col)
  :
    row = Simplex.uniform
  :=
    by
    have each := fun j : Fin 3 => nash col (Simplex.pure j)
    simp only [
      Normal.Reward.expected_flip,
      expected_reward,
      Simplex.density_pure
    ] at each
    have zero := each 0
    have one  := each 1
    have two  := each 2
    simp at zero one two
    refine eq_uniform row ?_ ?_
    · nlinarith
    · nlinarith

/-- At equilibrium no pure throw beats the column player, so it weighs its throws equally. -/
theorem
  col_eq_uniform
    {row  : Simplex (Fin 3)}
    {col  : Simplex (Fin 3)}
    (nash : reward.IsNash 0 row col)
  :
    col = Simplex.uniform
  :=
    by
    have each := fun i : Fin 3 => nash (Simplex.pure i) row
    simp only [
      Normal.Reward.expected_flip,
      expected_reward,
      Simplex.density_pure
    ] at each
    have zero := each 0
    have one  := each 1
    have two  := each 2
    simp at zero one two
    refine eq_uniform col ?_ ?_
    · nlinarith
    · nlinarith

/-- Rock-paper-scissors' unique Nash equilibrium is uniform play by both. -/
theorem
  isNash_iff
    (row : Simplex (Fin 3))
    (col : Simplex (Fin 3))
  :
    reward.IsNash 0 row col ↔ row = Simplex.uniform ∧ col = Simplex.uniform
  :=
    by
    refine ⟨fun nash => ⟨row_eq_uniform nash, col_eq_uniform nash⟩, fun uniform row' col' => ?_⟩
    rw [
      Normal.Reward.expected_flip,
      uniform.1,
      uniform.2,
      (expected_uniform row').1,
      (expected_uniform col').2
    ]
    simp

end Example.RockPaperScissors
