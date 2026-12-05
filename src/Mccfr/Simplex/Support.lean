import Mccfr.Simplex.Draw
import Mccfr.Simplex.Total
namespace Simplex

variable
  {V     : Type*}
  {Other : Type*}

/-- What some draw yields: the values of positive weight, Mathlib's `Function.support`. -/
def
  support
    (lottery : Simplex V)
  :
    Set V
  :=
    Function.support lottery.weights

@[simp]
theorem
  mem_support
    {lottery : Simplex V}
    {value   : V}
  :
    value ∈ lottery.support ↔ lottery.weights value ≠ 0
  :=
    Iff.rfl

theorem
  eq_of_mem_support_pure
    {value : V}
    {other : V}
    (drawn : other ∈ (pure value).support)
  :
    other = value
  :=
    ((Finsupp.single_apply_ne_zero (b := (1 : ℝ))).mp drawn).1

/-- A pure lottery yields its value. -/
theorem
  mem_support_pure_self
    (value : V)
  :
    value ∈ (pure value).support
  :=
    by
    simp [
      pure
    ]

theorem
  exists_of_mem_support_bind
    {lottery : Simplex V}
    {next    : V → Simplex Other}
    {other   : Other}
    (drawn   : other ∈ (lottery.bind next).support)
  :
    ∃ value, value ∈ lottery.support ∧ other ∈ (next value).support
  :=
    by
    rw [
      mem_support,
      weights_bind,
      Finsupp.sum,
      Finsupp.finsetSum_apply
    ] at drawn
    obtain ⟨v, inside, nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero drawn
    rw [
      Finsupp.smul_apply,
      smul_eq_mul
    ] at nonzero
    exact ⟨v, Finsupp.mem_support_iff.mp inside, right_ne_zero_of_mul nonzero⟩

/-- A draw from what a draw leads to is a draw from the bind. -/
theorem
  mem_support_bind_of_mem
    {lottery : Simplex V}
    {next    : V → Simplex Other}
    {value   : V}
    {other   : Other}
    (first   : value ∈ lottery.support)
    (second  : other ∈ (next value).support)
  :
    other ∈ (lottery.bind next).support
  :=
    by
    rw [
      mem_support,
      weights_bind,
      Finsupp.sum,
      Finsupp.finsetSum_apply
    ]
    simp only [
      Finsupp.smul_apply,
      smul_eq_mul
    ]
    intro vanish
    have semipos := fun v (_ : v ∈ lottery.weights.support) =>
      mul_nonneg
        (Convexity.StdSimplex.weights_nonneg (w := lottery) v)
        (Convexity.StdSimplex.weights_nonneg (w := next v)  other)
    have zero    := (Finset.sum_eq_zero_iff_of_nonneg semipos).mp vanish value (Finsupp.mem_support_iff.mpr first)
    exact mul_ne_zero first second zero

theorem
  exists_of_mem_support_map
    {function : V → Other}
    {lottery  : Simplex V}
    {other    : Other}
    (drawn    : other ∈ (lottery.map function).support)
  :
    ∃ value, value ∈ lottery.support ∧ other = function value
  :=
    by
    classical
    rw [
      mem_support,
      map,
      Convexity.StdSimplex.weights_map
    ] at drawn
    have inside := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr drawn)
    obtain ⟨v, mem, same⟩ := Finset.mem_image.mp inside
    exact ⟨v, Finsupp.mem_support_iff.mp mem, same.symm⟩

/-- A draw after drawing an edge is a draw from that edge's lottery. -/
theorem
  exists_of_mem_support_bind_draw
    {E     : Type*}
    [Fintype E]
    {odds  : Simplex E}
    {next  : E → Simplex Other}
    {other : Other}
    (drawn : other ∈ ((draw odds).bind next).support)
  :
    ∃ e, other ∈ (next e).support
  :=
    by
    obtain ⟨e, _, drawn⟩ := exists_of_mem_support_bind drawn
    exact ⟨e, drawn⟩

/-- Updating a function off a list leaves its values along the list alone. -/
theorem
  map_update_of_not_mem
    {Index  : Type*}
    [DecidableEq Index]
    {rest   : List Index}
    {values : Index → V}
    {index  : Index}
    {head   : V}
    (fresh  : index ∉ rest)
  :
    rest.map (Function.update values index head) = rest.map values
  :=
    List.map_congr_left fun _ inner => Function.update_of_ne (ne_of_mem_of_not_mem inner fresh) head values

/-- A measure below another on every draw has the smaller mean. -/
theorem
  mean_mono
    (lottery : Simplex V)
    {former  : V → ℝ}
    {latter  : V → ℝ}
    (below   : ∀ v ∈ lottery.support, former v ≤ latter v)
  :
    lottery.mean former ≤ lottery.mean latter
  :=
    by
    rw [
      mean_eq_sum,
      mean_eq_sum
    ]
    refine Finset.sum_le_sum fun v inside => ?_
    exact smul_le_smul_of_nonneg_left
      (below v (Finsupp.mem_support_iff.mp inside))
      (Convexity.StdSimplex.weights_nonneg v)

/-- A measure bounded on every draw has its mean bounded. -/
theorem
  mean_le_of_forall_le
    (lottery : Simplex V)
    {measure : V → ℝ}
    {bound   : ℝ}
    (bounded : ∀ v ∈ lottery.support, measure v ≤ bound)
  :
    lottery.mean measure ≤ bound
  :=
    by
    calc lottery.mean measure
      _ ≤ lottery.mean fun _ => bound := lottery.mean_mono bounded
      _ = bound                       := lottery.mean_const bound

variable
  [AddCommGroup V]

/-- A draw from summed lotteries sums one draw from each listed lottery. -/
theorem
  exists_of_mem_support_sum
    {Index   : Type*}
    (parts   : Index → Simplex V)
    (indices : List Index)
    (unique  : indices.Nodup)
    {value   : V}
    (drawn   : value ∈ (sum (indices.map parts)).support)
  :
    ∃ values : Index → V,
    (∀ i ∈ indices, values i ∈ (parts i).support) ∧
    value = (indices.map values).sum
  :=
    by
    classical
    induction indices generalizing value with
    | nil =>
      exact ⟨0, by simp, eq_of_mem_support_pure drawn⟩
    | cons index rest previous =>
      obtain ⟨head, first, tail⟩      := exists_of_mem_support_bind drawn
      obtain ⟨others, below, shifted⟩ := exists_of_mem_support_map tail
      obtain ⟨values, each, summed⟩   := previous (List.nodup_cons.mp unique).2 below
      have fresh := (List.nodup_cons.mp unique).1
      refine ⟨Function.update values index head, List.forall_mem_cons.mpr ⟨by simpa using first, ?_⟩, ?_⟩
      · exact fun i inner =>
          (Function.update_of_ne (ne_of_mem_of_not_mem inner fresh) head values).symm ▸ each i inner
      · simp [
          shifted,
          summed,
          map_update_of_not_mem fresh
        ]

/-- A draw from a total sums one draw from each lottery. -/
theorem
  exists_of_mem_support_total
    {Index : Type*}
    [Fintype Index]
    (parts : Index → Simplex V)
    {value : V}
    (drawn : value ∈ (total parts).support)
  :
    ∃ values : Index → V,
    (∀ i, values i ∈ (parts i).support) ∧
    value = ∑ i, values i
  :=
    by
    obtain ⟨values, each, summed⟩ := exists_of_mem_support_sum parts _ (Finset.nodup_toList _) drawn
    refine ⟨values, fun i => each i (Finset.mem_toList.mpr (Finset.mem_univ i)), ?_⟩
    rw [summed]
    exact Finset.sum_map_toList _ _

end Simplex
