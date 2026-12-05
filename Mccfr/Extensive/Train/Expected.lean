import Mccfr.Extensive.Train.Credit
import Mccfr.Extensive.Train.Potential
import Mccfr.Extensive.Train
import Mccfr.Regret.Blackwell
namespace Extensive

universe u v

variable
  {I : Type u}
  {E : Type v}
  [Fintype E]
  [Info I E]
  [Fintype I]
  [DecidableEq I]
  [DecidableEq E]

/-- On average, one MCCFR epoch stores exactly the deviation's gain. -/
theorem
  mean_walk_stored
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (seat       : Fin 2)
    (memory     : Memory I)
  :
    (extensive.walk memory).mean (extensive.stored comparator seat) =
    extensive.stored comparator seat memory +
    extensive.gain   comparator seat memory.current
  :=
    by
    rw [
      walk,
      Lottery.mean_map
    ]
    simp only [stored_update]
    rw [
      Lottery.mean_const_add,
      Lottery.mean_of_isLinearMap (extensive.isLinearMap_credit comparator seat memory.current),
      expect_sample,
      credit_flow
    ]

/-- Expected regret so far is the expected stored regret. -/
theorem
  sum_mean_gain_eq_mean_stored
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (seat       : Fin 2)
    (epochs     : ℕ)
  :
    ∑ t ∈ Finset.range epochs,
    (extensive.train t).mean (fun memory => extensive.gain comparator seat memory.current) =
    (extensive.train epochs).mean (extensive.stored comparator seat)
  :=
    by
    induction epochs with
    | zero =>
      simp [
        train,
        Lottery.mean_pure,
        stored
      ]
    | succ epoch previous =>
      rw [
        Finset.sum_range_succ,
        previous,
        train,
        Lottery.mean_bind
      ]
      simp only [mean_walk_stored]
      exact (Lottery.mean_add _ _ _).symm

/-- MCCFR with external sampling: in expectation, no fixed deviation gains a seat more than its
infosets' Blackwell bounds. -/
theorem
  sum_mean_gain_le
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (seat       : Fin 2)
    {bound      : ℝ}
    (bounded    : extensive.game.Bounded bound)
    (epochs     : ℕ)
  :
    ∑ t ∈ Finset.range epochs,
    (extensive.train t).mean (fun memory => extensive.gain comparator seat memory.current) ≤
    ∑ info ∈ (owned seat : Finset I), 2 * bound * √(Fintype.card (Menu info) * epochs)
  :=
    by
    have semipos := (abs_nonneg _).trans (extensive.game.abs_value_le comparator 0 bounded)
    rw [sum_mean_gain_eq_mean_stored]
    refine Lottery.mean_le_of_forall_le _ fun memory drawn => ?_
    exact extensive.stored_le comparator seat semipos epochs memory
      (extensive.potential_train_le bounded epochs memory drawn)

end Extensive
