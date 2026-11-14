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

theorem
  density_eq_zero_of_denom
    (weights : Weights Edge)
    (semineg : ¬ (0 < weights.denom))
  :
    weights.density = 0
  :=
    by
    funext edge
    have zero : weights.denom = 0 := le_antisymm (not_lt.mp semineg) weights.denom_nonneg
    have each := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => weights.semipos e).mp zero
    exact each edge (Finset.mem_univ edge)

end Weights
