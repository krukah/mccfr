import Mccfr.Extensive.Scaled
import Mccfr.Memory.Current
import Mccfr.Regret.Current
import Mccfr.Game.Average
import Mccfr.History.Valid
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
  {weights    : ℕ → ℝ}
  {epochs     : ℕ}

/-- Non-negative weights on reaches keep every weight non-negative. -/
theorem
  Scaled.weight_nonneg
    (scaled  : extensive.Scaled memory strategies weights epochs)
    (semipos : 0 ≤ weights)
    (info    : I)
  :
    0 ≤ memory.weight info
  :=
    by
    intro e
    rw [
      scaled,
      Finset.sum_apply
    ]
    exact Finset.sum_nonneg fun t _ =>
      mul_nonneg (mul_nonneg (semipos t) ((strategies t).reach_nonneg _)) ((strategies t info).density_nonneg e)

/-- Each epoch's policy sums to one, so the weights total the epochs' weighted reach. -/
theorem
  Scaled.sum_weight
    (scaled : extensive.Scaled memory strategies weights epochs)
    (info   : I)
  :
    ∑ e, memory.weight info e =
    ∑ t ∈ Finset.range epochs, weights t * (strategies t).reach (extensive.past info)
  :=
    by
    have unit := fun t => (strategies t info).sum_density
    simp only [
      scaled info,
      Finset.sum_apply,
      Pi.smul_apply,
      smul_eq_mul
    ]
    rw [Finset.sum_comm]
    simp only [
      ← Finset.mul_sum,
        unit,
        mul_one
    ]

/-- The average policy, scaled by the total weighted own reach, is the weighted sum of policies. -/
theorem
  Scaled.average_density_mul_sum
    (scaled  : extensive.Scaled memory strategies weights epochs)
    (semipos : 0 ≤ weights)
    (info    : I)
    (edge    : Menu info)
  :
    (memory.average info).density edge *
    ∑ t ∈ Finset.range epochs, weights t * (strategies t).reach (extensive.past info) =
    ∑ t ∈ Finset.range epochs, weights t * (strategies t).reach (extensive.past info) * (strategies t info).density edge
  :=
    by
    have normalized := Regret.current_density_mul_sum_of_nonneg _ (scaled.weight_nonneg semipos info) edge
    rw [scaled.sum_weight info] at normalized
    refine normalized.trans ?_
    rw [
      scaled,
      Finset.sum_apply
    ]
    rfl

/-- Along any history a player can have, the average's reach is the weighted average of the epochs' reaches. -/
theorem
  Scaled.mul_reach_average
    (scaled  : extensive.Scaled memory strategies weights epochs)
    (semipos : 0 ≤ weights)
    (player  : P)
    (choices : List (Choice I))
    (valid   : History.Valid extensive.past player choices)
  :
    (∑ t ∈ Finset.range epochs, weights t) * memory.average.reach choices =
    ∑ t ∈ Finset.range epochs, weights t * (strategies t).reach choices
  :=
    by
    induction choices with
    | nil =>
      simp [Strategy.reach_nil]
    | cons choice rest previous =>
      obtain ⟨_, same, below⟩ := valid
      have split := scaled.average_density_mul_sum semipos choice.1 choice.2
      rw [
        ← same,
        ← previous below
      ] at split
      simp only [Strategy.reach_cons]
      rw [
        mul_left_comm,
        split
      ]
      exact Finset.sum_congr rfl fun _ _ => by ring

/-- A deviation's value against the average strategy is the weighted average of its values against each epoch. -/
theorem
  Scaled.mul_value_average
    (heads      : HeadsUp P)
    (scaled     : extensive.Scaled memory strategies weights epochs)
    (semipos    : 0 ≤ weights)
    (comparator : Strategy I)
    (player     : P)
    (other      : P)
    (distinct   : other ≠ player)
  :
    (∑ t ∈ Finset.range epochs, weights t) * extensive.game.value (comparator.splice memory.average player) player =
    ∑ t ∈ Finset.range epochs, weights t *   extensive.game.value (comparator.splice (strategies t) player) player
  :=
    by
    have root := Game.averages (comparator := comparator) (strategies := strategies) heads other extensive.game
      (fun s valid => scaled.mul_reach_average semipos other s valid) distinct (fun _ => []) extensive.recalled trivial
    simpa [Strategy.reach_nil] using root

end Extensive
