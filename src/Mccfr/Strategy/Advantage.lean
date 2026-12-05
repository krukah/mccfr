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

/-- How much `comparator` gains over `strategy` on a table at `infos`, each infoset weighted by the comparator's
reach: linear in the table. -/
noncomputable def
  advantage
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (past       : I → List (Choice I))
    (infos      : Finset I)
  :
    Table I →ₗ[ℝ] ℝ
  where
    toFun table :=
      ∑ info ∈ infos,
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
    (infos      : Finset I)
    (table      : Table I)
  :
    comparator.advantage strategy past infos table =
    ∑ info ∈ infos,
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
    {infos      : Finset I}
    {info       : I}
    (member     : info ∈ infos)
    (weights    : Weights (Menu info))
  :
    comparator.advantage strategy past infos (Pi.single info weights) =
    comparator.reach (past info) *
    ((comparator info).density - (strategy info).density) ⬝ᵥ
    weights
  :=
    by
    rw [
      advantage_apply,
      Finset.sum_eq_single_of_mem info member,
      Pi.single_eq_same
    ]
    intro other _ distinct
    rw [
      Pi.single_eq_of_ne distinct,
      dotProduct_zero,
      mul_zero
    ]

end Strategy
