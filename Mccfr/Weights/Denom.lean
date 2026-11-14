import Mccfr.Weights
namespace Weights
variable {Edge : Type*} [CfrEdge Edge]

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
    (semineg : ¬0 < weights.denom)
  :
    weights.density = 0
  :=
    by
    funext edge
    apply le_antisymm
    · calc weights.density edge
        _ ≤ weights.denom := by
          apply Finset.single_le_sum (fun e _ => weights.semipos e)
          exact Finset.mem_univ edge
        _ ≤ 0 := by
          exact not_lt.mp semineg
    · exact weights.semipos edge

end Weights
