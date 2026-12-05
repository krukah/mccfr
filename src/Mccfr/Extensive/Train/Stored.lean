import Mccfr.Extensive.Credit
import Mccfr.Extensive.Blackwell
import Mccfr.Regret.Potential
import Mccfr.Simplex.DotProduct
import Mccfr.Strategy.Reach
import Mccfr.Memory.Update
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

/-- The regret `player` has stored, seen through `comparator`'s reach and policy. -/
noncomputable def
  stored
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (player     : P)
    (memory     : Memory I)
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
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (player     : P)
    (memory     : Memory I)
    (flow       : Table I)
    (past       : I → List (Choice I))
  :
    extensive.stored comparator player (memory.update flow past) =
    extensive.stored comparator player memory                     +
    extensive.credit comparator player memory.current flow
  :=
    by
    simp only [
      stored,
      credit_apply,
      Memory.update,
      dotProduct_add,
      Regret.density_dotProduct_gain,
      mul_add,
      Finset.sum_add_distrib
    ]

/-- A memory within Blackwell's potential stores at most the sum of its infosets' bounds. -/
theorem
  stored_le
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (player     : P)
    {bound      : ℝ}
    (semipos    : 0 ≤ bound)
    (epochs     : ℕ)
    (memory     : Memory I)
    (contained  : ∀ info,
      Regret.potential (memory.regret info) ≤ (2 * bound) ^ 2 * (Fintype.card (Menu info) * epochs))
  :
    extensive.stored comparator player memory ≤
    blackwell (I := I) bound epochs player
  :=
    by
    rw [blackwell]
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
