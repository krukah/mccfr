import Mccfr.Strategy.Reach
import Mccfr.Table
namespace Strategy

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [Fintype I]

/-- How much `comparator` gains over `strategy` on a table, each infoset weighted by the comparator's reach: linear
in the table. -/
noncomputable def
  advantage
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (past       : I → List (Choice I))
  :
    Table I →ₗ[ℝ] ℝ
  where
    toFun table :=
      ∑ info,
      comparator.reach (past info) *
      ((comparator info).density - (strategy info).density) ⬝ᵥ
      table info
    map_add' former latter := by
      simp only [
        Pi.add_apply,
        dotProduct_add,
        mul_add,
        Finset.sum_add_distrib
      ]
    map_smul' scale table := by
      simp only [
        Pi.smul_apply,
        dotProduct_smul,
        smul_eq_mul,
        RingHom.id_apply,
        Finset.mul_sum,
        mul_left_comm
      ]

theorem
  advantage_apply
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (past       : I → List (Choice I))
    (table      : Table I)
  :
    comparator.advantage strategy past table =
    ∑ info,
    comparator.reach (past info) *
    ((comparator info).density - (strategy info).density) ⬝ᵥ
    table info
  :=
    rfl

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
      advantage_apply,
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
