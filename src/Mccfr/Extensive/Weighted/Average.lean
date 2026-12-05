import Mccfr.Extensive.Solve
import Mccfr.Extensive.Weighted
import Mccfr.Regret.Current
import Mccfr.Game.Average
import Mccfr.Choice.Valid
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  {extensive  : Extensive I}
  {memory     : Memory I}
  {strategies : ℕ → Strategy I}
  {epochs     : ℕ}

/-- Vanilla CFR's weight is every epoch's policy, weighted by its own reach. -/
theorem
  weighted_solve
    [DecidableEq I]
    (extensive : Extensive I)
    (epochs    : ℕ)
  :
    extensive.Weighted (extensive.solve epochs) extensive.played epochs
  :=
    by
    intro info
    induction epochs with
    | zero =>
      simp [solve]
    | succ epoch previous =>
      rw [
          Finset.sum_range_succ,
        ← previous
      ]
      rfl

/-- Weighting by reach keeps every weight non-negative. -/
theorem
  Weighted.weight_nonneg
    (weighted : extensive.Weighted memory strategies epochs)
    (info     : I)
  :
    0 ≤ memory.weight info
  :=
    by
    intro e
    rw [
      weighted,
      Finset.sum_apply
    ]
    exact Finset.sum_nonneg fun t _ => mul_nonneg ((strategies t).reach_nonneg _) ((strategies t info).density_nonneg e)

/-- Each epoch's policy sums to one, so the weights total the epochs' reach. -/
theorem
  Weighted.sum_weight
    (weighted : extensive.Weighted memory strategies epochs)
    (info     : I)
  :
    ∑ e, memory.weight info e = Strategy.cumReach strategies epochs (extensive.past info)
  :=
    by
    have unit := fun t => (strategies t info).sum_density
    simp only [
      weighted info,
      Finset.sum_apply,
      Pi.smul_apply,
      smul_eq_mul
    ]
    rw [Finset.sum_comm]
    simp only [
      ← Finset.mul_sum,
        unit,
        mul_one,
        Strategy.cumReach
    ]

/-- The average policy, scaled by the total own reach, is the reach-weighted sum of policies. -/
theorem
  average_density_mul_sum
    (weighted : extensive.Weighted memory strategies epochs)
    (info     : I)
    (edge     : Menu info)
  :
    (memory.average info).density edge * Strategy.cumReach strategies epochs (extensive.past info) =
    ∑ t ∈ Finset.range epochs, (strategies t).reach (extensive.past info) * (strategies t info).density edge
  :=
    by
    have normalized := Regret.current_density_mul_sum_of_nonneg _ (weighted.weight_nonneg info) edge
    rw [weighted.sum_weight info] at normalized
    refine normalized.trans ?_
    rw [
      weighted,
      Finset.sum_apply
    ]
    rfl

/-- Along any history a player can have, the average's reach averages the epochs' reaches. -/
theorem
  mul_reach_average
    (weighted : extensive.Weighted memory strategies epochs)
    (player   : P)
    (choices  : List (Choice I))
    (valid    : Choice.Valid extensive.past player choices)
  :
    epochs * memory.average.reach choices = Strategy.cumReach strategies epochs choices
  :=
    by
    induction choices with
    | nil =>
      simp [
        Strategy.reach_nil,
        Strategy.cumReach
      ]
    | cons choice rest previous =>
      obtain ⟨_, same, below⟩ := valid
      have scaled := average_density_mul_sum weighted choice.1 choice.2
      rw [
        ← same,
        ← previous below
      ] at scaled
      simp only [
        Strategy.reach_cons,
        Strategy.cumReach
      ]
      rw [
        mul_left_comm,
        scaled
      ]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A deviation's value against the average strategy is the average of its values against each epoch. -/
theorem
  mul_value_average
    (heads      : HeadsUp P)
    (weighted   : extensive.Weighted memory strategies epochs)
    (comparator : Strategy I)
    (player     : P)
    (other      : P)
    (distinct   : other ≠ player)
  :
    epochs *                   extensive.game.value (comparator.splice memory.average player) player =
    ∑ t ∈ Finset.range epochs, extensive.game.value (comparator.splice (strategies t) player) player
  :=
    by
    have root := Game.averages (comparator := comparator) (strategies := strategies) heads other extensive.game
      (fun s valid => mul_reach_average weighted other s valid) distinct (fun _ => []) extensive.recalled trivial
    simpa [Strategy.reach_nil] using root

end Extensive
