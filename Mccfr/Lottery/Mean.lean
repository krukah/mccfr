import Mccfr.Lottery.Bind
import Mccfr.Lottery.Map
import Mccfr.Lottery.Pure
import Mccfr.Lottery.Support
namespace Lottery

variable
  {V     : Type*}
  {Other : Type*}

/-- The expected `measure` of a draw. -/
noncomputable def
  mean
    (lottery : Lottery V)
    (measure : V → ℝ)
  :
    ℝ
  :=
    Finsupp.linearCombination ℝ measure lottery.weights

theorem
  mean_eq_sum
    (lottery : Lottery V)
    (measure : V → ℝ)
  :
    lottery.mean measure = lottery.weights.sum fun v r => r * measure v
  :=
    by
    rw [
      mean,
      Finsupp.linearCombination_apply
    ]
    rfl

/-- The weights sum to one, so a constant comes out of the sum whole. -/
theorem
  weights_sum_mul_const
    (lottery  : Lottery V)
    (constant : ℝ)
  :
    (lottery.weights.sum fun _ r => r * constant) = constant
  :=
    by
    rw [← Finsupp.sum_mul]
    rw [
      show (lottery.weights.sum fun _ r => r) = 1 from Convexity.StdSimplex.total lottery,
      one_mul
    ]

theorem
  mean_pure
    (value   : V)
    (measure : V → ℝ)
  :
    (pure value).mean measure = measure value
  :=
    by
    simp [
      mean,
      pure
    ]

theorem
  mean_bind
    (lottery : Lottery V)
    (next    : V → Lottery Other)
    (measure : Other → ℝ)
  :
    (lottery.bind next).mean measure = lottery.mean fun v => (next v).mean measure
  :=
    by
    rw [
      mean,
      weights_bind,
      map_finsuppSum,
      mean_eq_sum
    ]
    simp [mean]

theorem
  mean_map
    (function : V → Other)
    (lottery  : Lottery V)
    (measure  : Other → ℝ)
  :
    (lottery.map function).mean measure = lottery.mean fun v => measure (function v)
  :=
    by
    rw [
      mean,
      map,
      Convexity.StdSimplex.weights_map,
      Finsupp.linearCombination_mapDomain
    ]
    rfl

theorem
  mean_const
    (lottery  : Lottery V)
    (constant : ℝ)
  :
    lottery.mean (fun _ => constant) = constant
  :=
    by
    rw [
      mean_eq_sum,
      weights_sum_mul_const
    ]

theorem
  mean_add
    (lottery : Lottery V)
    (former  : V → ℝ)
    (latter  : V → ℝ)
  :
    lottery.mean (fun v => former v + latter v) = lottery.mean former + lottery.mean latter
  :=
    by
    simp only [
      mean_eq_sum,
      mul_add,
      Finsupp.sum_add
    ]

theorem
  mean_const_add
    (lottery : Lottery V)
    (shift   : ℝ)
    (measure : V → ℝ)
  :
    lottery.mean (fun v => shift + measure v) = shift + lottery.mean measure
  :=
    by
    rw [
      mean_add,
      mean_const
    ]

theorem
  mean_const_mul
    (lottery : Lottery V)
    (scale   : ℝ)
    (measure : V → ℝ)
  :
    lottery.mean (fun v => scale * measure v) = scale * lottery.mean measure
  :=
    by
    simp only [
      mean_eq_sum,
      Finsupp.mul_sum,
      mul_left_comm
    ]

theorem
  mean_sub
    (lottery : Lottery V)
    (former  : V → ℝ)
    (latter  : V → ℝ)
  :
    lottery.mean (fun v => former v - latter v) = lottery.mean former - lottery.mean latter
  :=
    by
    simp only [
      mean_eq_sum,
      mul_sub,
      Finsupp.sum_sub
    ]

theorem
  mean_div
    (lottery : Lottery V)
    (measure : V → ℝ)
    (divisor : ℝ)
  :
    lottery.mean (fun v => measure v / divisor) = lottery.mean measure / divisor
  :=
    by
    simp only [
      mean_eq_sum,
      div_eq_mul_inv,
      Finsupp.sum_mul,
      mul_assoc
    ]

theorem
  mean_finset_sum
    {Index   : Type*}
    (lottery : Lottery V)
    (indices : Finset Index)
    (measure : Index → V → ℝ)
  :
    lottery.mean (fun v => ∑ i ∈ indices, measure i v) = ∑ i ∈ indices, lottery.mean (measure i)
  :=
    by
    simp only [
      mean_eq_sum,
      Finset.mul_sum
    ]
    exact Finsupp.sum_finsetSum_comm _ _

/-- A measure below another on every draw has the smaller mean. -/
theorem
  mean_mono
    (lottery : Lottery V)
    {former  : V → ℝ}
    {latter  : V → ℝ}
    (below   : ∀ v, v ∈ lottery.support → former v ≤ latter v)
  :
    lottery.mean former ≤ lottery.mean latter
  :=
    by
    rw [
      mean_eq_sum,
      mean_eq_sum
    ]
    refine Finset.sum_le_sum fun v inside => ?_
    exact mul_le_mul_of_nonneg_left
      (below v (Finsupp.mem_support_iff.mp inside))
      (Convexity.StdSimplex.weights_nonneg v)

theorem
  mean_nonneg
    (lottery : Lottery V)
    {measure : V → ℝ}
    (semipos : ∀ v, 0 ≤ measure v)
  :
    0 ≤ lottery.mean measure
  :=
    by
    rw [mean_eq_sum]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (Convexity.StdSimplex.weights_nonneg v) (semipos v)

/-- A linear measure's mean is the measure of the expectation. -/
theorem
  mean_of_isLinearMap
    [AddCommGroup V]
    [Module ℝ V]
    {measure : V → ℝ}
    (linear  : IsLinearMap ℝ measure)
    (lottery : Lottery V)
  :
    lottery.mean measure = measure lottery.expect
  :=
    by
    rw [
      ← expect_map_of_isLinearMap linear,
        expect,
        map,
        Convexity.StdSimplex.weights_map,
        Finsupp.linearCombination_mapDomain
    ]
    rfl

/-- A measure bounded on every draw has its mean bounded. -/
theorem
  mean_le_of_forall_le
    (lottery : Lottery V)
    {measure : V → ℝ}
    {bound   : ℝ}
    (bounded : ∀ v, v ∈ lottery.support → measure v ≤ bound)
  :
    lottery.mean measure ≤ bound
  :=
    by
    calc lottery.mean measure
      _ ≤ lottery.mean fun _ => bound := lottery.mean_mono bounded
      _ = bound                       := lottery.mean_const bound

end Lottery
