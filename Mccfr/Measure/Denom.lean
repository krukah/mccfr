import Mccfr.Measure
namespace Measure

variable
  {Edge : Type*}
  [CfrEdge Edge]

/-- Total weight. Rust: `Flow::regret_denom`, `Flow::weight_denom`. -/
def
  denom
    (measure : Measure Edge)
  :
    ℝ
  :=
    ∑ e, measure.density e

/-- The total weight of a measure is non-negative. -/
theorem
  denom_nonneg
    (measure : Measure Edge)
  :
    0 ≤ measure.denom
  :=
    by
    apply Finset.sum_nonneg
    intro edge _
    exact measure.semipos edge

/-- A measure totals zero exactly iff every weight is zero. -/
theorem
  denom_eq_zero_iff
    (measure : Measure Edge)
  :
    measure.denom = 0 ↔ measure.density = 0
  :=
    by
    rw [
      denom,
      Finset.sum_eq_zero_iff_of_nonneg fun e _ => measure.semipos e,
      funext_iff
    ]
    simp

/-- A measure without positive total has no weight. -/
theorem
  density_eq_zero
    (measure : Measure Edge)
    (semineg : ¬ 0 < measure.denom)
  :
    measure.density = 0
  :=
    measure.denom_eq_zero_iff.mp (le_antisymm (not_lt.mp semineg) measure.denom_nonneg)

end Measure
