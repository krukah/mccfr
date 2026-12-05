import Mccfr.Simplex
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

/-- Children whose masses split a parent's by a policy sum to at most the parent's. -/
theorem
  sum_le_weighted
    {Index   : Type*}
    [Fintype Index]
    (policy  : Simplex Index)
    (masses  : Index → ℝ)
    (other   : ℝ)
    (each    : ∀ i, masses i ≤ other * policy.density i)
  :
    ∑ i, masses i ≤ other
  :=
    by
    calc ∑ i, masses i
      _ ≤ ∑ i, other * policy.density i := Finset.sum_le_sum fun i _ => each i
      _ = other := by rw [← Finset.mul_sum, policy.sum_density, mul_one]

/-- If at most one child can be nonzero, the children sum to at most any bound on each. -/
theorem
  sum_le_of_unique
    {Index   : Type*}
    [Fintype Index]
    (masses  : Index → ℝ)
    (live    : Index → Prop)
    (other   : ℝ)
    (unique  : ∀ i j, live i → live j → i = j)
    (each    : ∀ i, masses i ≤ other)
    (dead    : ∀ i, ¬ live i → masses i = 0)
    (semipos : 0 ≤ other)
  :
    ∑ i, masses i ≤ other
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
    {Index  : Type*}
    [Fintype Index]
    (values : Index → ℝ)
    (masses : Index → ℝ)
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
    {Index   : Type*}
    [Fintype Index]
    (values  : Index → ℝ)
    (live    : Index → Prop)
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

end CfrGame
