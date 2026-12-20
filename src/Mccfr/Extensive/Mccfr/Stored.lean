import Mccfr.Extensive.Credit
import Mccfr.Extensive.Mccfr
namespace Extensive

variable
  [Info I E P]
  [Fintype I]
  (extensive : Extensive I)
  (comparator : Strategy I)
  (player : P)

/-- The regret `player` has stored, seen through `comparator`'s reach and policy. -/
noncomputable def
  stored
    (memory : Memory I)
  :
    ℝ
  :=
    ∑ info ∈ infosetsOf player,
    comparator.reach (extensive.past info) *
    (comparator info).density ⬝ᵥ
    memory.regret info

/-- Updating adds the table's credit at the current strategy. -/
theorem
  stored_update
    (memory : Memory I)
    (table  : Table I)
    (past   : InfosetPast I)
  :
    extensive.stored comparator player (memory.update table past) =
    extensive.stored comparator player memory                     +
    extensive.credit comparator player memory.currentStrategy table
  :=
    by
    simp only [
      stored,
      Strategy.advantage_apply,
      Memory.update,
      dotProduct_add,
      Regret.density_dotProduct_instantaneousRegret,
      mul_add,
      Finset.sum_add_distrib
    ]

/-- A memory within Blackwell's potential stores at most the sum of its infosets' bounds. -/
theorem
  stored_le
    {bound     : ℝ}
    (semipos   : 0 ≤ bound)
    (epochs    : ℕ)
    (memory    : Memory I)
    (contained : memory.Contained bound epochs)
  :
    extensive.stored comparator player memory ≤
    blackwell I bound epochs player
  :=
    by
    rw [blackwell]
    refine Finset.sum_le_sum fun info _ => ?_
    have doubled : 0 ≤ 2 * bound := by linarith
    exact comparator.reach_mul_dotProduct_le_of_forall_le (extensive.past info) info
      (Regret.blackwell_nonneg doubled epochs) (Regret.le_blackwell_of_potential_le doubled (contained info))

variable
  {sampler : Sampler I}
  {bound : ℝ}

/-- On average, one MCCFR epoch stores exactly the deviation's gain. -/
theorem
  mean_mccfrStep_stored
    (estimates  : extensive.Estimates bound sampler)
    (comparator : Strategy I)
    (player     : P)
    (memory     : Memory I)
  :
    (extensive.mccfrStep sampler memory).mean (extensive.stored comparator player) =
    extensive.stored        comparator player memory +
    extensive.deviationGain comparator player memory.currentStrategy
  :=
    by
    rw [
      mccfrStep_eq_map,
      Simplex.mean_map
    ]
    simp only [stored_update]
    rw [
      Simplex.mean_const_add,
      Simplex.mean_of_isLinearMap (extensive.credit comparator player memory.currentStrategy).isLinear,
      estimates.mean_eq_counterfactualTable,
      credit_counterfactualTable
    ]

/-- Expected regret so far is the expected stored regret. -/
theorem
  sum_mean_deviationGain_eq_mean_stored
    (estimates  : extensive.Estimates bound sampler)
    (comparator : Strategy I)
    (player     : P)
    (epochs     : ℕ)
  :
    ∑ t ∈ Finset.range epochs,
    (extensive.mccfr sampler t).mean (fun memory => extensive.deviationGain comparator player memory.currentStrategy) =
    (extensive.mccfr sampler epochs).mean (extensive.stored comparator player)
  :=
    by
    induction epochs with
    | zero =>
      simp [
        mccfr,
        stored
      ]
    | succ epoch previous =>
      rw [
        Finset.sum_range_succ,
        previous,
        mccfr,
        Simplex.monad_bind_eq_bind,
        Simplex.mean_bind
      ]
      simp only [extensive.mean_mccfrStep_stored estimates]
      exact (map_add _ _ _).symm

/-- MCCFR under any sampler that estimates the counterfactual table: in expectation, no fixed deviation gains a player
more than its infosets' Blackwell bounds. -/
theorem
  sum_mean_deviationGain_le_of_estimates
    (comparator : Strategy I)
    (player     : P)
    (bounded    : extensive.game.Bounded bound)
    (estimates  : extensive.Estimates bound sampler)
    (epochs     : ℕ)
  :
    ∑ t ∈ Finset.range epochs,
    (extensive.mccfr sampler t).mean (fun memory => extensive.deviationGain comparator player memory.currentStrategy) ≤
    blackwell I bound epochs player
  :=
    by
    rw [extensive.sum_mean_deviationGain_eq_mean_stored estimates]
    exact Simplex.mean_le_of_forall_le _ fun memory drawn => extensive.stored_le comparator player
      (extensive.game.bound_nonneg player bounded) epochs memory
      (extensive.contained_mccfr estimates epochs memory drawn)

variable
  [DecidableEq E]

/-- MCCFR with external sampling: in expectation, no fixed deviation gains a player more than its
infosets' Blackwell bounds. -/
theorem
  sum_mean_deviationGain_le
    (comparator : Strategy I)
    (player     : P)
    (bounded    : extensive.game.Bounded bound)
    (epochs     : ℕ)
  :
    ∑ t ∈ Finset.range epochs,
    (extensive.mccfrExternal t).mean (fun memory => extensive.deviationGain comparator player memory.currentStrategy) ≤
    blackwell I bound epochs player
  :=
    extensive.sum_mean_deviationGain_le_of_estimates comparator player bounded
      (extensive.estimates_externalSampling bounded) epochs

end Extensive
