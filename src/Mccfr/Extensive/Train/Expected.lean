import Mccfr.Extensive.Decompose
import Mccfr.Extensive.Train.Stored
import Mccfr.Extensive.Train.Potential
import Mccfr.Extensive.Train
import Mccfr.Regret.Blackwell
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
  [DecidableEq I]

/-- On average, one MCCFR epoch stores exactly the deviation's gain. -/
theorem
  mean_walk_stored
    (extensive  : Extensive I)
    {sampler    : Sampler I}
    {bound      : ℝ}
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
    (extensive  : Extensive I)
    {sampler    : Sampler I}
    {bound      : ℝ}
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
    (extensive  : Extensive I)
    {sampler    : Sampler I}
    (comparator : Strategy I)
    (player     : P)
    {bound      : ℝ}
    (bounded    : extensive.game.Bounded bound)
    (samples    : extensive.Samples bound sampler)
    (epochs     : ℕ)
  :
    ∑ t ∈ Finset.range epochs,
    (extensive.learn sampler t).mean (fun memory => extensive.gain comparator player memory.current) ≤
    blackwell I bound epochs player
  :=
    by
    have semipos := (abs_nonneg _).trans (extensive.game.abs_value_le comparator player bounded)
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
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (player     : P)
    {bound      : ℝ}
    (bounded    : extensive.game.Bounded bound)
    (epochs     : ℕ)
  :
    ∑ t ∈ Finset.range epochs,
    (extensive.train t).mean (fun memory => extensive.gain comparator player memory.current) ≤
    blackwell I bound epochs player
  :=
    extensive.sum_mean_gain_le_of_samples comparator player bounded (extensive.samples_sample bounded) epochs

end Extensive
