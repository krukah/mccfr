import Mccfr.State.Spec.CfrEdge

namespace Regret
variable {Edge : Type*} [CfrEdge Edge]

/-- Total positive regret. Rust: `Flow::regret_denom`. -/
noncomputable def
  regretDenom
    (regret : Edge → ℝ)
  :
    ℝ
  :=
    ∑ e, regret⁺ e

theorem
  regretDenom_nonneg
    (regret : Edge → ℝ)
  :
    0 ≤ regretDenom regret
  :=
    by
    apply Finset.sum_nonneg
    intro edge _
    exact posPart_nonneg regret edge

theorem
  posPart_eq_zero_of_regretDenom
    (regret : Edge → ℝ)
    (semineg : ¬0 < regretDenom regret)
  :
    regret⁺ = 0
  :=
    by
    funext edge
    apply le_antisymm
    · calc regret⁺ edge
        _ ≤ regretDenom regret := by
          apply Finset.single_le_sum (fun e _ => posPart_nonneg regret e)
          exact Finset.mem_univ edge
        _ ≤ 0 := by
          exact not_lt.mp semineg
    · exact posPart_nonneg regret edge

end Regret
