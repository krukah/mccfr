import Mccfr.Strategy.DotProduct
import Mccfr.Extensive.Credit
import Mccfr.Extensive.Blackwell
import Mccfr.Extensive.Train
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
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
    ∑ info ∈ myturn player,
    comparator.reach (extensive.past info) *
    (comparator info).density ⬝ᵥ
    memory.regret info

/-- Updating adds the flow's credit at the current strategy. -/
theorem
  stored_update
    (memory : Memory I)
    (flow   : Table I)
    (past   : Past I)
  :
    extensive.stored comparator player (memory.update flow past) =
    extensive.stored comparator player memory                     +
    extensive.credit comparator player memory.current flow
  :=
    by
    simp only [
      stored,
      Strategy.advantage_apply,
      Memory.update,
      dotProduct_add,
      Regret.density_dotProduct_gain,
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
    have doubled  : 0 ≤ 2 * bound := by linarith
    have each     := Regret.le_blackwell_of_potential_le doubled (contained info)
    have positive := Regret.blackwell_nonneg (E := Menu info) doubled epochs
    exact comparator.reach_mul_dotProduct_le_of_forall_le (extensive.past info) info positive each

variable
  [DecidableEq I]
  {sampler : Sampler I}
  {bound : ℝ}

/-- On average, one MCCFR epoch stores exactly the deviation's gain. -/
theorem
  mean_walk_stored
    (samples    : extensive.Samples bound sampler)
    (comparator : Strategy I)
    (player     : P)
    (memory     : Memory I)
  :
    (extensive.walk sampler memory).mean (extensive.stored comparator player) =
    extensive.stored comparator player memory +
    extensive.gain   comparator player memory.current
  :=
    by
    rw [
      walk,
      Simplex.mean_map
    ]
    simp only [stored_update]
    rw [
      Simplex.mean_const_add,
      Simplex.mean_of_isLinearMap (extensive.credit comparator player memory.current).isLinear,
      samples.mean_eq_flow,
      credit_flow
    ]

/-- Expected regret so far is the expected stored regret. -/
theorem
  sum_mean_gain_eq_mean_stored
    (samples    : extensive.Samples bound sampler)
    (comparator : Strategy I)
    (player     : P)
    (epochs     : ℕ)
  :
    ∑ t ∈ Finset.range epochs,
    (extensive.learn sampler t).mean (fun memory => extensive.gain comparator player memory.current) =
    (extensive.learn sampler epochs).mean (extensive.stored comparator player)
  :=
    by
    induction epochs with
    | zero =>
      simp [
        learn,
        Simplex.mean_pure,
        stored
      ]
    | succ epoch previous =>
      rw [
        Finset.sum_range_succ,
        previous,
        learn,
        Simplex.mean_bind
      ]
      simp only [extensive.mean_walk_stored samples]
      exact (map_add _ _ _).symm

/-- MCCFR under any sampler that estimates the flow: in expectation, no fixed deviation gains a player more than
its infosets' Blackwell bounds. -/
theorem
  sum_mean_gain_le_of_samples
    (comparator : Strategy I)
    (player     : P)
    (bounded    : extensive.game.Bounded bound)
    (samples    : extensive.Samples bound sampler)
    (epochs     : ℕ)
  :
    ∑ t ∈ Finset.range epochs,
    (extensive.learn sampler t).mean (fun memory => extensive.gain comparator player memory.current) ≤
    blackwell I bound epochs player
  :=
    by
    have semipos := extensive.game.bound_nonneg player bounded
    rw [extensive.sum_mean_gain_eq_mean_stored samples]
    refine Simplex.mean_le_of_forall_le _ fun memory drawn => ?_
    exact extensive.stored_le comparator player semipos epochs memory
      (extensive.contained_learn samples epochs memory drawn)

variable
  [DecidableEq E]

/-- MCCFR with external sampling: in expectation, no fixed deviation gains a player more than its
infosets' Blackwell bounds. -/
theorem
  sum_mean_gain_le
    (comparator : Strategy I)
    (player     : P)
    (bounded    : extensive.game.Bounded bound)
    (epochs     : ℕ)
  :
    ∑ t ∈ Finset.range epochs,
    (extensive.train t).mean (fun memory => extensive.gain comparator player memory.current) ≤
    blackwell I bound epochs player
  :=
    extensive.sum_mean_gain_le_of_samples comparator player bounded (extensive.samples_sample bounded) epochs

end Extensive
