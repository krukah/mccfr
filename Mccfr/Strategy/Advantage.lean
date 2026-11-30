import Mccfr.Strategy.Reach
import Mccfr.Table
namespace Strategy

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]
  [Fintype Info]

/-- How much `comparator` gains over `strategy` on `table`, each infoset weighted by the comparator's reach. -/
noncomputable def
  advantage
    (comparator : Strategy Info)
    (strategy   : Strategy Info)
    (past       : Info → List (Choice Info))
    (table      : Table Info)
  :
    ℝ
  :=
    ∑ info,
    comparator.reach (past info) *
    ((comparator info).density - (strategy info).density) ⬝ᵥ
    table info

theorem
  advantage_zero
    (comparator : Strategy Info)
    (strategy   : Strategy Info)
    (past       : Info → List (Choice Info))
  :
    comparator.advantage strategy past 0 = 0
  :=
    by
    simp [advantage]

theorem
  advantage_add
    (comparator : Strategy Info)
    (strategy   : Strategy Info)
    (past       : Info → List (Choice Info))
    (former     : Table Info)
    (latter     : Table Info)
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
    (comparator : Strategy Info)
    (strategy   : Strategy Info)
    (past       : Info → List (Choice Info))
    (tables     : Index → Table Info)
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
    [DecidableEq Info]
    (comparator : Strategy Info)
    (strategy   : Strategy Info)
    (past       : Info → List (Choice Info))
    (info       : Info)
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
