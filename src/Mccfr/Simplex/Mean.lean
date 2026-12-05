import Mccfr.Simplex.Bind
import Mccfr.Simplex.Pure
namespace Simplex

variable
  {V     : Type*}
  {Other : Type*}
  {W     : Type*}
  [AddCommGroup W]
  [Module ℝ W]

/-- The expected `measure` of a draw: Mathlib's `linearCombination` of the weights. -/
noncomputable def
  mean
    (lottery : Simplex V)
    (measure : V → W)
  :
    W
  :=
    Finsupp.linearCombination ℝ measure lottery.weights

theorem
  mean_eq_sum
    (lottery : Simplex V)
    (measure : V → W)
  :
    lottery.mean measure = lottery.weights.sum fun v r => r • measure v
  :=
    Finsupp.linearCombination_apply ℝ lottery.weights

theorem
  mean_pure
    (value   : V)
    (measure : V → W)
  :
    (pure value).mean measure = measure value
  :=
    by
    simp [
      mean,
      pure
    ]

theorem
  mean_map
    (function : V → Other)
    (lottery  : Simplex V)
    (measure  : Other → W)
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
  mean_bind
    (lottery : Simplex V)
    (next    : V → Simplex Other)
    (measure : Other → W)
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
  mean_const
    (lottery  : Simplex V)
    (constant : W)
  :
    lottery.mean (fun _ => constant) = constant
  :=
    by
    have total := Convexity.StdSimplex.total lottery
    rw [Finsupp.sum] at total
    rw [
        mean_eq_sum,
        Finsupp.sum,
      ← Finset.sum_smul,
        total,
        one_smul
    ]

theorem
  mean_add
    (lottery : Simplex V)
    (former  : V → W)
    (latter  : V → W)
  :
    lottery.mean (fun v => former v + latter v) = lottery.mean former + lottery.mean latter
  :=
    by
    simp only [
      mean_eq_sum,
      smul_add,
      Finsupp.sum_add
    ]

theorem
  mean_const_add
    (lottery : Simplex V)
    (shift   : W)
    (measure : V → W)
  :
    lottery.mean (fun v => shift + measure v) = shift + lottery.mean measure
  :=
    by
    rw [
      mean_add,
      mean_const
    ]

theorem
  mean_sub
    (lottery : Simplex V)
    (former  : V → W)
    (latter  : V → W)
  :
    lottery.mean (fun v => former v - latter v) = lottery.mean former - lottery.mean latter
  :=
    by
    simp only [
      mean_eq_sum,
      smul_sub,
      Finsupp.sum_sub
    ]

theorem
  mean_finset_sum
    {Index   : Type*}
    (lottery : Simplex V)
    (indices : Finset Index)
    (measure : Index → V → W)
  :
    lottery.mean (fun v => ∑ i ∈ indices, measure i v) = ∑ i ∈ indices, lottery.mean (measure i)
  :=
    by
    simp only [
      mean_eq_sum,
      Finset.smul_sum
    ]
    exact Finsupp.sum_finsetSum_comm _ _

/-- Over finitely many edges, a bind's mean sums each edge's mean by its probability. -/
theorem
  mean_bind_eq_sum
    {E       : Type*}
    [Fintype E]
    (odds    : Simplex E)
    (next    : E → Simplex Other)
    (measure : Other → W)
  :
    (odds.bind next).mean measure = ∑ e, odds.density e • (next e).mean measure
  :=
    by
    rw [
      mean_bind,
      mean_eq_sum
    ]
    exact Finsupp.sum_fintype _ _ fun e => zero_smul ℝ ((next e).mean measure)

/-- A linear measure's mean is the measure of the mean draw. -/
theorem
  mean_of_isLinearMap
    [AddCommGroup V]
    [Module ℝ V]
    {measure : V → W}
    (linear  : IsLinearMap ℝ measure)
    (lottery : Simplex V)
  :
    lottery.mean measure = measure (lottery.mean id)
  :=
    (LinearMap.map_finsupp_linearCombination (linear.mk' measure) lottery.weights).symm

theorem
  mean_const_mul
    (lottery : Simplex V)
    (scale   : ℝ)
    (measure : V → ℝ)
  :
    lottery.mean (fun v => scale * measure v) = scale * lottery.mean measure
  :=
    by
    simp only [
      mean_eq_sum,
      smul_eq_mul,
      Finsupp.mul_sum,
      mul_left_comm
    ]

theorem
  mean_div
    (lottery : Simplex V)
    (measure : V → ℝ)
    (divisor : ℝ)
  :
    lottery.mean (fun v => measure v / divisor) = lottery.mean measure / divisor
  :=
    by
    simp only [
      mean_eq_sum,
      smul_eq_mul,
      div_eq_mul_inv,
      Finsupp.sum_mul,
      mul_assoc
    ]

theorem
  mean_nonneg
    (lottery : Simplex V)
    {measure : V → ℝ}
    (semipos : ∀ v, 0 ≤ measure v)
  :
    0 ≤ lottery.mean measure
  :=
    by
    rw [mean_eq_sum]
    exact Finset.sum_nonneg fun v _ => smul_nonneg (Convexity.StdSimplex.weights_nonneg v) (semipos v)

end Simplex
