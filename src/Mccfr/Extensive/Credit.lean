import Mccfr.Extensive.Myturn
import Mccfr.Strategy.Reach
import Mccfr.Table
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]
  [Fintype I]

/-- What a table of counterfactual values credits `seat` for deviating from `strategy` to `comparator`: each of its
infosets' advantage, weighted by the comparator's reach. Linear in the table. -/
noncomputable def
  credit
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (seat       : Fin 2)
    (strategy   : Strategy I)
  :
    Table I →ₗ[ℝ] ℝ
  where
    toFun flow :=
      ∑ info ∈ myturn seat,
      comparator.reach (extensive.past info) *
      ((comparator info).density - (strategy info).density) ⬝ᵥ
      flow info
    map_add' former latter := by
      simp only [
        Pi.add_apply,
        dotProduct_add,
        mul_add,
        Finset.sum_add_distrib
      ]
    map_smul' scale flow := by
      simp only [
        Pi.smul_apply,
        dotProduct_smul,
        smul_eq_mul,
        RingHom.id_apply,
        Finset.mul_sum,
        mul_left_comm
      ]

theorem
  credit_apply
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (seat       : Fin 2)
    (strategy   : Strategy I)
    (flow       : Table I)
  :
    extensive.credit comparator seat strategy flow =
    ∑ info ∈ myturn seat,
    comparator.reach (extensive.past info) *
    ((comparator info).density - (strategy info).density) ⬝ᵥ
    flow info
  :=
    rfl

end Extensive
