import Mathlib
import Style.Allowlist

/-- A value per edge, of any sign. Rust: `Utility`, per edge. -/
abbrev
  Weights
    (E : Type*)
  :=
    E → ℝ

namespace Weights

variable
  {E : Type*}

/-- Weights within `bound` of zero span at most twice `bound`. -/
theorem
  diam_range_le_of_forall_abs_le
    [Nonempty E]
    (weights : Weights E)
    {bound   : ℝ}
    (bounded : ∀ e, |weights e| ≤ bound)
  :
    Metric.diam (Set.range weights) ≤ 2 * bound
  :=
    by
    have semipos := (abs_nonneg _).trans (bounded (Classical.arbitrary E))
    refine Metric.diam_le_of_subset_closedBall (x := 0) semipos (Set.range_subset_iff.mpr fun e => ?_)
    rw [
      mem_closedBall_zero_iff,
      Real.norm_eq_abs
    ]
    exact bounded e

/-- Two weights differ by at most the span of all of them. -/
theorem
  abs_sub_le_diam_range
    [Finite E]
    (weights : Weights E)
    (e       : E)
    (e'      : E)
  :
    |weights e - weights e'| ≤ Metric.diam (Set.range weights)
  :=
    by
    rw [← Real.dist_eq]
    exact Metric.dist_le_diam_of_mem (Set.finite_range weights).isBounded ⟨e, rfl⟩ ⟨e', rfl⟩

end Weights
