import Mccfr.Extensive.Solve
import Mccfr.Extensive.Weighted
import Mccfr.Extensive.Scaled.Average
import Mccfr.Strategy.CumReach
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
    simpa [Strategy.cumReach] using weighted.scaled.average_density_mul_sum (fun _ => zero_le_one) info edge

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
    simpa using weighted.scaled.mul_value_average heads (fun _ => zero_le_one) comparator player other distinct

end Extensive
