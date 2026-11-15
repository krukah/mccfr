import Mccfr.Extensive.Solve
import Mccfr.Regret.Normalize
import Mccfr.State.Spec.CfrGame.Average
import Mccfr.State.Steps.Choice.Valid
namespace Extensive

variable
  {Info : Type*}
  {Edge : Type*}
  [CfrEdge Edge]
  [CfrInfo Info Edge]
  [DecidableEq Info]

/-- Vanilla CFR's weight is every epoch's policy, weighted by its own reach. -/
theorem
  weight_solve
    (extensive : Extensive Info)
    (info      : Info)
    (epochs    : ℕ)
  :
    (extensive.solve epochs).weight info =
    ∑ t ∈ Finset.range epochs,
    (extensive.current t).reach (extensive.past info) • (extensive.current t info).density
  :=
    by
    induction epochs with
    | zero =>
      simp [solve]
    | succ epoch previous =>
      rw [Finset.sum_range_succ, ← previous]
      rfl

/-- The average policy, scaled by the total own reach, is the reach-weighted sum of policies. -/
theorem
  average_mul_sum
    (extensive : Extensive Info)
    (info      : Info)
    (edge      : Menu info)
    (epochs    : ℕ)
  :
    ((extensive.solve epochs).average info).density edge *
    ∑ t ∈ Finset.range epochs, (extensive.current t).reach (extensive.past info) =
    ∑ t ∈ Finset.range epochs,
    (extensive.current t).reach (extensive.past info) * (extensive.current t info).density edge
  :=
    by
    have semipos : ∀ e, 0 ≤ (extensive.solve epochs).weight info e := by
      intro e
      rw [weight_solve, Finset.sum_apply]
      exact Finset.sum_nonneg fun t _ =>
        mul_nonneg ((extensive.current t).reach_nonneg _) ((extensive.current t info).semipos e)
    have total : ∑ e, (extensive.solve epochs).weight info e =
        ∑ t ∈ Finset.range epochs, (extensive.current t).reach (extensive.past info) := by
      have unit := fun t => (extensive.current t info).unitary
      simp only [weight_solve, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, unit, mul_one]
    have normalized := Regret.density_mul_sum _ semipos edge
    rw [total] at normalized
    refine normalized.trans ?_
    rw [weight_solve, Finset.sum_apply]
    rfl

/-- Along any history a seat can have, the average's reach averages the epochs' reaches. -/
theorem
  averaged
    (extensive : Extensive Info)
    (seat      : Fin 2)
    (epochs    : ℕ)
    (choices   : List (Choice Info))
    (valid     : Choice.Valid extensive.past seat choices)
  :
    epochs * (extensive.solve epochs).average.reach choices =
    ∑ t ∈ Finset.range epochs, (extensive.current t).reach choices
  :=
    by
    induction choices with
    | nil =>
      simp [Strategy.reach_nil]
    | cons choice rest previous =>
      obtain ⟨_, same, below⟩ := valid
      have scaled := extensive.average_mul_sum choice.1 choice.2 epochs
      rw [← same, ← previous below] at scaled
      simp only [Strategy.reach_cons]
      calc _
        _ = _ := by ring
        _ = _ := scaled
        _ = _ := Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A deviation's value against the average strategy is the average of its values against each epoch. -/
theorem
  mul_value_average
    (extensive  : Extensive Info)
    (comparator : Strategy Info)
    (seat       : Fin 2)
    (other      : Fin 2)
    (distinct   : other ≠ seat)
    (epochs     : ℕ)
  :
    epochs * extensive.game.value (comparator.splice (extensive.solve epochs).average seat) seat =
    ∑ t ∈ Finset.range epochs, extensive.game.value (comparator.splice (extensive.current t) seat) seat
  :=
    by
    have root := CfrGame.averages (comparator := comparator) (strategies := extensive.current)
      (fun s valid => extensive.averaged other epochs s valid) distinct extensive.game (fun _ => [])
      extensive.recalled trivial
    simpa [Strategy.reach_nil] using root

end Extensive
