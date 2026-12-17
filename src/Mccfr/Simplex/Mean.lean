import Mccfr.Simplex.Bind
namespace Simplex

variable
  {V     : Type*}
  {Other : Type*}
  {W     : Type*}
  [AddCommGroup W]
  [Module ℝ W]

/-- The expected `measure` of a draw: Mathlib's `linearCombination` of the weights, linear in the measure. -/
noncomputable def
  mean
    (lottery : Simplex V)
  :
    (V → W) →ₗ[ℝ] W
  where
    toFun measure := Finsupp.linearCombination ℝ measure lottery.weights
    map_add' former latter := by
      simp [Finsupp.linearCombination_apply]
    map_smul' scale measure := by
      simp [
        Finsupp.linearCombination_apply,
        smul_comm _ scale,
        Finsupp.smul_sum
      ]

theorem
  mean_eq_sum
    (lottery : Simplex V)
    (measure : V → W)
  :
    lottery.mean measure = lottery.weights.sum fun v r => r • measure v
  :=
    Finsupp.linearCombination_apply ℝ lottery.weights

/-- Over finitely many draws, a mean is the density-weighted sum. -/
theorem
  mean_eq_sum_density
    [Fintype V]
    (lottery : Simplex V)
    (measure : V → W)
  :
    lottery.mean measure = ∑ v, lottery.density v • measure v
  :=
    (mean_eq_sum lottery measure).trans (Finsupp.sum_fintype _ _ fun v => zero_smul ℝ (measure v))

/-- Over finitely many edges, a real mean is the dot product with the density. -/
theorem
  density_dotProduct
    [Fintype V]
    (lottery : Simplex V)
    (measure : V → ℝ)
  :
    lottery.density ⬝ᵥ measure = lottery.mean measure
  :=
    (mean_eq_sum_density lottery measure).symm

@[simp]
theorem
  mean_pure
    (value   : V)
    (measure : V → W)
  :
    (pure value).mean measure = measure value
  :=
    by
    simp [
      mean_eq_sum,
      pure
    ]

@[simp]
theorem
  mean_map
    (function : V → Other)
    (lottery  : Simplex V)
    (measure  : Other → W)
  :
    (lottery.map function).mean measure = lottery.mean fun v => measure (function v)
  :=
    Finsupp.linearCombination_mapDomain (f := function) (l := lottery.weights)

@[simp]
theorem
  mean_bind
    (lottery : Simplex V)
    (next    : V → Simplex Other)
    (measure : Other → W)
  :
    (lottery.bind next).mean measure = lottery.mean fun v => (next v).mean measure
  :=
    by
    calc (lottery.bind next).mean measure
      _ = Finsupp.linearCombination ℝ measure (lottery.weights.sum fun v r => r • (next v).weights) :=
        congrArg (Finsupp.linearCombination ℝ measure) (weights_bind lottery next)
      _ = lottery.weights.sum fun v r => Finsupp.linearCombination ℝ measure (r • (next v).weights) :=
        map_finsuppSum _ _ _
      _ = lottery.mean fun v => (next v).mean measure                                               :=
        Finsupp.sum_congr fun _ _ => map_smul _ _ _

@[simp]
theorem
  mean_const
    (lottery  : Simplex V)
    (constant : W)
  :
    lottery.mean (fun _ => constant) = constant
  :=
    by
    simpa [
        mean_eq_sum,
        Finsupp.sum,
      ← Finset.sum_smul
    ] using congrArg (fun total => total • constant) lottery.total

theorem
  mean_const_add
    (lottery : Simplex V)
    (shift   : W)
    (measure : V → W)
  :
    lottery.mean (fun v => shift + measure v) = shift + lottery.mean measure
  :=
    (map_add lottery.mean (fun _ => shift) measure).trans (congrArg (fun mean => mean + _) (lottery.mean_const shift))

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
      mean_eq_sum_density
    ]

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

/-- Scaling a measure into any space scales its mean. -/
theorem
  mean_const_smul
    (lottery : Simplex V)
    (scale   : ℝ)
    (measure : V → W)
  :
    lottery.mean (fun v => scale • measure v) = scale • lottery.mean measure
  :=
    map_smul lottery.mean scale measure

/-- Scaling a measure scales its mean. -/
theorem
  mean_const_mul
    (lottery : Simplex V)
    (scale   : ℝ)
    (measure : V → ℝ)
  :
    lottery.mean (fun v => scale * measure v) = scale * lottery.mean measure
  :=
    map_smul lottery.mean scale measure

theorem
  mean_div
    (lottery : Simplex V)
    (measure : V → ℝ)
    (divisor : ℝ)
  :
    lottery.mean (fun v => measure v / divisor) = lottery.mean measure / divisor
  :=
    by
    simpa only [div_eq_inv_mul] using lottery.mean_const_mul divisor⁻¹ measure

theorem
  mean_nonneg
    (lottery : Simplex V)
    {measure : V → ℝ}
    (semipos : ∀ v, 0 ≤ measure v)
  :
    0 ≤ lottery.mean measure
  :=
    (Finset.sum_nonneg fun v _ => smul_nonneg (Convexity.StdSimplex.weights_nonneg v) (semipos v)).trans_eq
      (mean_eq_sum lottery measure).symm

end Simplex
