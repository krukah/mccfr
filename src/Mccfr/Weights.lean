import Mathlib
import Style

/-- A value per edge, of any sign. -/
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

/-- Scaling weights scales their span. -/
theorem
  diam_range_smul_le
    [Finite E]
    (scale   : ℝ)
    {weights : Weights E}
    {range   : ℝ}
    (bounded : Metric.diam (Set.range weights) ≤ range)
  :
    Metric.diam (Set.range (scale • weights)) ≤ |scale| * range
  :=
    by
    have semipos := Metric.diam_nonneg.trans bounded
    refine Metric.diam_le_of_forall_dist_le (mul_nonneg (abs_nonneg scale) semipos) ?_
    intro x ⟨e, left⟩ y ⟨e', right⟩
    rw [
      ← left,
      ← right,
        Real.dist_eq,
        Pi.smul_apply,
        Pi.smul_apply,
        smul_eq_mul,
        smul_eq_mul,
      ← mul_sub,
        abs_mul
    ]
    exact mul_le_mul_of_nonneg_left ((weights.abs_sub_le_diam_range e e').trans bounded) (abs_nonneg scale)

/-- If at most one child can be nonzero, the children sum to at most any bound on each. -/
theorem
  sum_le_of_unique
    [Fintype E]
    (masses  : Weights E)
    (live    : E → Prop)
    (bound   : ℝ)
    (unique  : ∀ i j, live i → live j → i = j)
    (each    : ∀ i, masses i ≤ bound)
    (dead    : ∀ i, ¬ live i → masses i = 0)
    (semipos : 0 ≤ bound)
  :
    ∑ i, masses i ≤ bound
  :=
    by
    by_cases some : ∃ i, live i
    · obtain ⟨i, alive⟩ := some
      rw [Fintype.sum_eq_single i fun j distinct => dead j fun lives => distinct (unique j i lives alive)]
      exact each i
    · rw [Finset.sum_eq_zero fun i _ => dead i fun lives => some ⟨i, lives⟩]
      exact semipos

/-- Children each bounded by `bound` times their mass sum to at most `bound` times the total mass. -/
theorem
  abs_sum_le_mul_sum
    [Fintype E]
    (values : Weights E)
    (masses : Weights E)
    (bound  : ℝ)
    (each   : ∀ i, |values i| ≤ bound * masses i)
  :
    |∑ i, values i| ≤ bound * ∑ i, masses i
  :=
    by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => each i)

/-- If at most one child can be nonzero, the children's sum is bounded as each child is. -/
theorem
  abs_sum_le_of_unique
    [Fintype E]
    (values  : Weights E)
    (live    : E → Prop)
    (bound   : ℝ)
    (unique  : ∀ i j, live i → live j → i = j)
    (each    : ∀ i, |values i| ≤ bound)
    (dead    : ∀ i, ¬ live i → values i = 0)
    (semipos : 0 ≤ bound)
  :
    |∑ i, values i| ≤ bound
  :=
    by
    have quiet := fun i silent => abs_eq_zero.mpr (dead i silent)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_of_unique _ live bound unique each quiet semipos)

end Weights
