import Mccfr.Strategy.Reach
import Mccfr.Table
namespace Strategy

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]
  [Fintype I]

/-- How much `comparator` gains over `strategy` on `table`, each infoset weighted by the comparator's reach. -/
noncomputable def
  advantage
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (past       : I → List (Choice I))
    (table      : Table I)
  :
    ℝ
  :=
    ∑ info,
    comparator.reach (past info) *
    ((comparator info).density - (strategy info).density) ⬝ᵥ
    table info

theorem
  advantage_zero
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (past       : I → List (Choice I))
  :
    comparator.advantage strategy past 0 = 0
  :=
    by
    simp [advantage]

theorem
  advantage_add
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (past       : I → List (Choice I))
    (former     : Table I)
    (latter     : Table I)
  :
    comparator.advantage strategy past (former + latter) =
    comparator.advantage strategy past former +
    comparator.advantage strategy past latter
  :=
    by
    simp only [
      advantage,
      Pi.add_apply,
      dotProduct_add,
      mul_add,
      Finset.sum_add_distrib
    ]

theorem
  advantage_sum
    {Index      : Type*}
    [Fintype Index]
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (past       : I → List (Choice I))
    (tables     : Index → Table I)
  :
    comparator.advantage strategy past (∑ i, tables i) =
    ∑ i, comparator.advantage strategy past (tables i)
  :=
    by
    simp only [
      advantage,
      Finset.sum_apply,
      dotProduct_sum,
      Finset.mul_sum
    ]
    exact Finset.sum_comm

theorem
  advantage_single
    [DecidableEq I]
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (past       : I → List (Choice I))
    (info       : I)
    (weights    : Weights (Menu info))
  :
    comparator.advantage strategy past (Pi.single info weights) =
    comparator.reach (past info) *
    ((comparator info).density - (strategy info).density) ⬝ᵥ
    weights
  :=
    by
    rw [
      advantage,
      Fintype.sum_eq_single info,
      Pi.single_eq_same
    ]
    intro other distinct
    rw [
      Pi.single_eq_of_ne distinct,
      dotProduct_zero,
      mul_zero
    ]

end Strategy
