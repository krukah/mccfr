import Mathlib
namespace CfrGame

/-- A weighted sum of children's gains is the weighted difference of their values. -/
theorem
  sum_weighted
    {Value   : Type*}
    {Index   : Type*}
    [Fintype Index]
    (measure : Value → ℝ)
    (tables  : Index → Value)
    (weights : Index → ℝ)
    (former  : Index → ℝ)
    (latter  : Index → ℝ)
    (other   : ℝ)
    (reach   : ℝ)
    (each    : ∀ i, measure (tables i) = other * weights i * reach * (former i - latter i))
  :
    ∑ i, measure (tables i) =
    other * reach * (∑ i, weights i * former i - ∑ i, weights i * latter i)
  :=
    by
    rw [
      ← Finset.sum_sub_distrib,
        Finset.mul_sum
    ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [each i]
    ring

end CfrGame
