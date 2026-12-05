import Mccfr.Extensive.Solve
import Mccfr.Extensive.Weighted
import Mccfr.Regret.Normalize
import Mccfr.State.Spec.CfrGame.Average
import Mccfr.State.Steps.Choice.Valid
namespace Extensive

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]
  {extensive  : Extensive Info}
  {memory     : Memory Info}
  {strategies : ℕ → Strategy Info}
  {epochs     : ℕ}

/-- Vanilla CFR's weight is every epoch's policy, weighted by its own reach. -/
theorem
  weighted_solve
    [DecidableEq Info]
    (extensive : Extensive Info)
    (epochs    : ℕ)
  :
    extensive.Weighted (extensive.solve epochs) extensive.current epochs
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
    (info     : Info)
  :
    ∀ e, 0 ≤ memory.weight info e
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
    (info     : Info)
  :
    ∑ e, memory.weight info e = ∑ t ∈ Finset.range epochs, (strategies t).reach (extensive.past info)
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
        mul_one
    ]

/-- The average policy, scaled by the total own reach, is the reach-weighted sum of policies. -/
theorem
  average_density_mul_sum
    (weighted : extensive.Weighted memory strategies epochs)
    (info     : Info)
    (edge     : Menu info)
  :
    (memory.average info).density edge *
    ∑ t ∈ Finset.range epochs, (strategies t).reach (extensive.past info) =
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

/-- Along any history a seat can have, the average's reach averages the epochs' reaches. -/
theorem
  mul_reach_average
    (weighted : extensive.Weighted memory strategies epochs)
    (seat     : Fin 2)
    (choices  : List (Choice Info))
    (valid    : Choice.Valid extensive.past seat choices)
  :
    epochs *                   memory.average.reach choices =
    ∑ t ∈ Finset.range epochs, (strategies t).reach choices
  :=
    by
    induction choices with
    | nil =>
      simp [Strategy.reach_nil]
    | cons choice rest previous =>
      obtain ⟨_, same, below⟩ := valid
      have scaled := average_density_mul_sum weighted choice.1 choice.2
      rw [
        ← same,
        ← previous below
      ] at scaled
      simp only [Strategy.reach_cons]
      calc _
        _ = _ := by ring
        _ = _ := scaled
        _ = _ := Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A deviation's value against the average strategy is the average of its values against each epoch. -/
theorem
  mul_value_average
    (weighted   : extensive.Weighted memory strategies epochs)
    (comparator : Strategy Info)
    (seat       : Fin 2)
    (other      : Fin 2)
    (distinct   : other ≠ seat)
  :
    epochs *                   extensive.game.value (comparator.splice memory.average seat) seat =
    ∑ t ∈ Finset.range epochs, extensive.game.value (comparator.splice (strategies t) seat) seat
  :=
    by
    have root := CfrGame.averages (comparator := comparator) (strategies := strategies)
      (fun s valid => mul_reach_average weighted other s valid) distinct extensive.game (fun _ => [])
      extensive.recalled trivial
    simpa [Strategy.reach_nil] using root

end Extensive
