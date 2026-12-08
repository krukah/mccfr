import Mccfr.Extensive
import Mccfr.Memory.Current
import Mccfr.Game.Average
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- `memory`'s weight is the first `epochs` strategies' policies, each weighted by its epoch's weight and its own
reach: the weighted average strategy of [Brown & Sandholm 2019a]. -/
def
  Scaled
    (extensive  : Extensive I)
    (memory     : Memory I)
    (strategies : ℕ → Strategy I)
    (weights    : ℕ → ℝ)
    (epochs     : ℕ)
  :
    Prop
  :=
    ∀ info,
    memory.weight info =
    ∑ t ∈ Finset.range epochs, (weights t * (strategies t).reach (extensive.past info)) • (strategies t info).density

variable
  {extensive  : Extensive I}
  {memory     : Memory I}
  {strategies : ℕ → Strategy I}
  {weights    : ℕ → ℝ}
  {epochs     : ℕ}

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
    have nonneg     : 0 ≤ memory.weight info := scaled info ▸ Finset.sum_nonneg fun t _ =>
      smul_nonneg (mul_nonneg (semipos t) ((strategies t).reach_nonneg _)) (strategies t info).density_nonneg
    have normalized := Regret.current_density_mul_sum_of_nonneg _ nonneg edge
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
  :
    (∑ t ∈ Finset.range epochs, weights t) * extensive.game.value (comparator.splice memory.average player) player =
    ∑ t ∈ Finset.range epochs, weights t *   extensive.game.value (comparator.splice (strategies t) player) player
  :=
    by
    obtain ⟨other, rival⟩ := heads.exists_ne player
    have root := Game.averages (comparator := comparator) (strategies := strategies) heads other extensive.game
      (fun s valid => scaled.mul_reach_average semipos other s valid) rival (fun _ => []) extensive.recalled trivial
    simpa [Strategy.reach_nil] using root

/-- The first `epochs` linear weights total `epochs (epochs + 1) / 2`. -/
theorem
  sum_range_add_one
    (epochs : ℕ)
  :
    ∑ t ∈ Finset.range epochs, ((t : ℝ) + 1) = epochs * (epochs + 1) / 2
  :=
    by
    induction epochs with
    | zero =>
      simp
    | succ epoch previous =>
      rw [
        Finset.sum_range_succ,
        previous
      ]
      push_cast
      ring

/-- The first `epochs` squared linear weights total `epochs (epochs + 1) (2 epochs + 1) / 6`. -/
theorem
  sum_range_add_one_sq
    (epochs : ℕ)
  :
    ∑ t ∈ Finset.range epochs, ((t : ℝ) + 1) ^ 2 = (epochs : ℝ) * (epochs + 1) * (2 * epochs + 1) / 6
  :=
    by
    induction epochs with
    | zero =>
      simp
    | succ epoch previous =>
      rw [
        Finset.sum_range_succ,
        previous
      ]
      push_cast
      ring

end Extensive
