import Mccfr.Lottery.Bind
import Mccfr.Lottery.Map
import Mccfr.Lottery.Pure
import Mccfr.Lottery.Support
namespace Lottery

variable
  {Value : Type*}
  {Other : Type*}

/-- The expected `measure` of a draw. -/
noncomputable def
  mean
    (lottery : Lottery Value)
    (measure : Value → ℝ)
  :
    ℝ
  :=
    ∑ s, lottery.odds.density s * measure (lottery.value s)

theorem
  mean_pure
    (value   : Value)
    (measure : Value → ℝ)
  :
    (pure value).mean measure = measure value
  :=
    by
    change ∑ _ : PUnit, (1 : ℝ) * measure value = measure value
    simp

theorem
  mean_bind
    (lottery : Lottery Value)
    (next    : Value → Lottery Other)
    (measure : Other → ℝ)
  :
    (lottery.bind next).mean measure =
    ∑ s, lottery.odds.density s * (next (lottery.value s)).mean measure
  :=
    by
    rw [
      mean,
      bind,
      Fintype.sum_sigma
    ]
    simp only [
      mean,
      Simplex.density_mk,
      Finset.mul_sum,
      mul_assoc
    ]

theorem
  mean_map
    (function : Value → Other)
    (lottery  : Lottery Value)
    (measure  : Other → ℝ)
  :
    (lottery.map function).mean measure = lottery.mean fun v => measure (function v)
  :=
    by
    rfl

theorem
  mean_const_add
    (lottery : Lottery Value)
    (shift   : ℝ)
    (measure : Value → ℝ)
  :
    lottery.mean (fun v => shift + measure v) = shift + lottery.mean measure
  :=
    by
    simp only [
        mean,
        mul_add,
        Finset.sum_add_distrib,
      ← Finset.sum_mul,
        lottery.odds.unitary,
        one_mul
    ]

theorem
  mean_add
    (lottery : Lottery Value)
    (former  : Value → ℝ)
    (latter  : Value → ℝ)
  :
    lottery.mean (fun v => former v + latter v) = lottery.mean former + lottery.mean latter
  :=
    by
    simp only [
      mean,
      mul_add,
      Finset.sum_add_distrib
    ]

theorem
  mean_const
    (lottery  : Lottery Value)
    (constant : ℝ)
  :
    lottery.mean (fun _ => constant) = constant
  :=
    by
    simp only [
        mean,
      ← Finset.sum_mul,
        lottery.odds.unitary,
        one_mul
    ]

theorem
  mean_sub
    (lottery : Lottery Value)
    (former  : Value → ℝ)
    (latter  : Value → ℝ)
  :
    lottery.mean (fun v => former v - latter v) = lottery.mean former - lottery.mean latter
  :=
    by
    simp only [
      mean,
      mul_sub,
      Finset.sum_sub_distrib
    ]

theorem
  mean_div
    (lottery : Lottery Value)
    (measure : Value → ℝ)
    (divisor : ℝ)
  :
    lottery.mean (fun v => measure v / divisor) = lottery.mean measure / divisor
  :=
    by
    simp only [
      mean,
      mul_div_assoc',
      Finset.sum_div
    ]

theorem
  mean_sum
    {Index   : Type*}
    (lottery : Lottery Value)
    (indices : Finset Index)
    (measure : Index → Value → ℝ)
  :
    lottery.mean (fun v => ∑ i ∈ indices, measure i v) = ∑ i ∈ indices, lottery.mean (measure i)
  :=
    by
    simp only [
      mean,
      Finset.mul_sum
    ]
    exact Finset.sum_comm

/-- A measure below another on every draw has the smaller mean. -/
theorem
  mean_mono
    (lottery : Lottery Value)
    {former  : Value → ℝ}
    {latter  : Value → ℝ}
    (below   : ∀ v, lottery.Support v → former v ≤ latter v)
  :
    lottery.mean former ≤ lottery.mean latter
  :=
    by
    refine Finset.sum_le_sum fun s _ => ?_
    exact mul_le_mul_of_nonneg_left (below _ ⟨s, rfl⟩) (lottery.odds.semipos s)

theorem
  mean_nonneg
    (lottery : Lottery Value)
    {measure : Value → ℝ}
    (semipos : ∀ v, 0 ≤ measure v)
  :
    0 ≤ lottery.mean measure
  :=
    by
    exact Finset.sum_nonneg fun s _ => mul_nonneg (lottery.odds.semipos s) (semipos _)

/-- A linear measure's mean is the measure of the expectation. -/
theorem
  mean_linear
    [AddCommGroup Value]
    [Module ℝ Value]
    {measure : Value → ℝ}
    (linear  : IsLinearMap ℝ measure)
    (lottery : Lottery Value)
  :
    lottery.mean measure = measure lottery.expect
  :=
    by
    rw [← expect_map linear]
    rfl

/-- A measure bounded on every draw has its mean bounded. -/
theorem
  mean_le
    (lottery : Lottery Value)
    {measure : Value → ℝ}
    {bound   : ℝ}
    (bounded : ∀ v, lottery.Support v → measure v ≤ bound)
  :
    lottery.mean measure ≤ bound
  :=
    by
    calc lottery.mean measure
      _ ≤ ∑ s, lottery.odds.density s * bound := by
        refine Finset.sum_le_sum fun s _ => ?_
        exact mul_le_mul_of_nonneg_left (bounded _ ⟨s, rfl⟩) (lottery.odds.semipos s)
      _ = bound := by rw [← Finset.sum_mul, lottery.odds.unitary, one_mul]

end Lottery
