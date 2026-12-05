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
  [DecidableEq E]

/-- On average, one MCCFR epoch stores exactly the deviation's gain. -/
theorem
  mean_walk_stored
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (player     : P)
    (memory     : Memory I)
  :
    (extensive.walk memory).mean (extensive.stored comparator player) =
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
      mean_sample,
      credit_flow
    ]

/-- Expected regret so far is the expected stored regret. -/
theorem
  sum_mean_gain_eq_mean_stored
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (player     : P)
    (epochs     : ℕ)
  :
    ∑ t ∈ Finset.range epochs,
    (extensive.train t).mean (fun memory => extensive.gain comparator player memory.current) =
    (extensive.train epochs).mean (extensive.stored comparator player)
  :=
    by
    induction epochs with
    | zero =>
      simp [
        train,
        Simplex.mean_pure,
        stored
      ]
    | succ epoch previous =>
      rw [
        Finset.sum_range_succ,
        previous,
        train,
        Simplex.mean_bind
      ]
      simp only [mean_walk_stored]
      exact (Simplex.mean_add _ _ _).symm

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
    ∑ info ∈ (myturn player : Finset I), 2 * bound * √(Fintype.card (Menu info) * epochs)
  :=
    by
    have semipos := (abs_nonneg _).trans (extensive.game.abs_value_le comparator player bounded)
    rw [sum_mean_gain_eq_mean_stored]
    refine Simplex.mean_le_of_forall_le _ fun memory drawn => ?_
    exact extensive.stored_le comparator player semipos epochs memory
      (extensive.potential_train_le bounded epochs memory drawn)

end Extensive
