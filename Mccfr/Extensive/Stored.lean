import Mccfr.Extensive.Owned
import Mccfr.Regret.Potential
import Mccfr.Simplex.DotProduct
import Mccfr.Strategy.Reach
import Mccfr.Memory.Update
namespace Extensive

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]
  [Fintype Info]

/-- The regret `seat` has stored, seen through `comparator`'s reach and policy. -/
noncomputable def
  stored
    (extensive  : Extensive Info)
    (comparator : Strategy Info)
    (seat       : Fin 2)
    (memory     : Memory Info)
  :
    ℝ
  :=
    ∑ info ∈ owned seat,
    comparator.reach (extensive.past info) *
    (comparator info).density ⬝ᵥ
    memory.regret info

/-- What one flow adds to the stored regret. -/
noncomputable def
  credit
    (extensive  : Extensive Info)
    (comparator : Strategy Info)
    (seat       : Fin 2)
    (strategy   : Strategy Info)
    (flow       : Table Info)
  :
    ℝ
  :=
    ∑ info ∈ owned seat,
    comparator.reach (extensive.past info) *
    ((comparator info).density - (strategy info).density) ⬝ᵥ
    flow info

theorem
  isLinearMap_credit
    (extensive  : Extensive Info)
    (comparator : Strategy Info)
    (seat       : Fin 2)
    (strategy   : Strategy Info)
  :
    IsLinearMap ℝ (extensive.credit comparator seat strategy)
  :=
    by
    constructor
    · intro former latter
      simp only [
        credit,
        Pi.add_apply,
        dotProduct_add,
        mul_add,
        Finset.sum_add_distrib
      ]
    · intro scale flow
      simp only [
        credit,
        Pi.smul_apply,
        dotProduct_smul,
        smul_eq_mul,
        Finset.mul_sum
      ]
      exact Finset.sum_congr rfl fun _ _ => by ring

/-- Updating adds the flow's credit at the current strategy. -/
theorem
  stored_update
    (extensive  : Extensive Info)
    (comparator : Strategy Info)
    (seat       : Fin 2)
    (memory     : Memory Info)
    (flow       : Table Info)
    (reach      : Info → ℝ)
  :
    extensive.stored comparator seat (memory.update flow reach) =
    extensive.stored comparator seat memory                     +
    extensive.credit comparator seat memory.current flow
  :=
    by
    simp only [
      stored,
      credit,
      Memory.update,
      dotProduct_add,
      Regret.density_dotProduct_gain,
      mul_add,
      Finset.sum_add_distrib
    ]

/-- A memory within Blackwell's potential stores at most the sum of its infosets' bounds. -/
theorem
  stored_le
    (extensive  : Extensive Info)
    (comparator : Strategy Info)
    (seat       : Fin 2)
    {bound      : ℝ}
    (semipos    : 0 ≤ bound)
    (epochs     : ℕ)
    (memory     : Memory Info)
    (contained  : ∀ info,
      Regret.potential (memory.regret info) ≤ (2 * bound) ^ 2 * (Fintype.card (Menu info) * epochs))
  :
    extensive.stored comparator seat memory ≤
    ∑ info ∈ (owned seat : Finset Info), 2 * bound * √(Fintype.card (Menu info) * epochs)
  :=
    by
    refine Finset.sum_le_sum fun info _ => ?_
    have root     : √((2 * bound) ^ 2 * (Fintype.card (Menu info) * epochs)) =
        2 * bound * √(Fintype.card (Menu info) * epochs) := by
      rw [
        Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by linarith)
      ]
    have each     := fun a => (Regret.le_sqrt_potential (memory.regret info) a).trans
      (root ▸ Real.sqrt_le_sqrt (contained info))
    have average  := (comparator info).dotProduct_le_of_forall_le each
    have positive : 0 ≤ 2 * bound * √(Fintype.card (Menu info) * epochs) := by positivity
    have scaled   := mul_le_mul_of_nonneg_left average (comparator.reach_nonneg (extensive.past info))
    exact scaled.trans (mul_le_of_le_one_left positive (comparator.reach_le_one (extensive.past info)))

end Extensive
