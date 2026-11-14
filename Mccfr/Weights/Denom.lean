import Mccfr.Weights
namespace Weights

variable
  {Edge : Type*}
  [CfrEdge Edge]

/-- Total weight. Rust: `Flow::regret_denom`, `Flow::weight_denom`. -/
def
  denom
    (weights : Weights Edge)
  :
    ℝ
  :=
    ∑ e, weights.density e

theorem
  denom_nonneg
    (weights : Weights Edge)
  :
    0 ≤ weights.denom
  :=
    by
    apply Finset.sum_nonneg
    intro edge _
    exact weights.semipos edge

/-- Weights total zero exactly when every weight is zero. -/
theorem
  denom_eq_zero_iff
    (weights : Weights Edge)
  :
    weights.denom = 0 ↔ weights.density = 0
  :=
    by
    rw [
      denom,
      Finset.sum_eq_zero_iff_of_nonneg fun e _ => weights.semipos e,
      funext_iff
    ]
    simp

end Weights
