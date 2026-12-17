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

variable
  {lottery : Simplex V}
  {value   : V}

theorem
  mem_support
  :
    value ∈ lottery.support ↔ lottery.weights value ≠ 0
  :=
    Iff.rfl

/-- A sure thing yields its value alone. -/
@[simp]
theorem
  mem_support_pure
    {other : V}
  :
    other ∈ (pure value).support ↔ other = value
  :=
    by
    classical
    simp [
      mem_support,
      pure,
      Convexity.StdSimplex.single,
      Finsupp.single_apply,
      eq_comm
    ]

/-- A bind yields what some first draw leads to. -/
@[simp]
theorem
  mem_support_bind
    {next  : V → Simplex Other}
    {other : Other}
  :
    other ∈ (lottery.bind next).support ↔ ∃ value, value ∈ lottery.support ∧ other ∈ (next value).support
  :=
    by
    simp [
      mem_support,
      weights_bind,
      Finsupp.sum,
      Finset.sum_eq_zero_iff_of_nonneg fun value _ =>
        mul_nonneg (lottery.weights_nonneg value) ((next value).weights_nonneg other)
    ]

/-- A relabelled lottery yields the labels of what it yielded. -/
@[simp]
theorem
  mem_support_map
    {function : V → Other}
    {other    : Other}
  :
    other ∈ (lottery.map function).support ↔ ∃ value, value ∈ lottery.support ∧ function value = other
  :=
    by
    simp [
      ← bind_pure_comp,
        eq_comm
    ]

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
    calc lottery.mean former
      _ = lottery.weights.sum fun v r => r • former v := mean_eq_sum lottery former
      _ ≤ lottery.weights.sum fun v r => r • latter v :=
        Finset.sum_le_sum fun v inside => smul_le_smul_of_nonneg_left
          (below v (Finsupp.mem_support_iff.mp inside)) (Convexity.StdSimplex.weights_nonneg v)
      _ = lottery.mean latter                         := (mean_eq_sum lottery latter).symm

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
    (lottery.mean_mono (latter := fun _ => bound) bounded).trans_eq (lottery.mean_const bound)

variable
  [AddCommGroup V]

/-- A draw from summed lotteries sums one draw from each listed lottery. -/
theorem
  exists_of_mem_support_sum
    {Index   : Type*}
    (parts   : Index → Simplex V)
    (indices : List Index)
    (unique  : indices.Nodup)
    (drawn   : value ∈ (sum (indices.map parts)).support)
  :
    ∃ values : Index → V,
    (∀ i ∈ indices, values i ∈ (parts i).support) ∧
    (indices.map values).sum = value
  :=
    by
    classical
    induction indices generalizing value with
    | nil =>
      exact ⟨0, by simp, (mem_support_pure.mp drawn).symm⟩
    | cons index rest previous =>
      obtain ⟨head, first, tail⟩      := mem_support_bind.mp drawn
      obtain ⟨others, below, shifted⟩ := mem_support_map.mp tail
      obtain ⟨values, each, summed⟩   := previous (List.nodup_cons.mp unique).2 below
      have agrees : ∀ i ∈ rest, Function.update values index head i = values i := fun i inner =>
        Function.update_of_ne (ne_of_mem_of_not_mem inner (List.nodup_cons.mp unique).1) head values
      refine ⟨Function.update values index head, List.forall_mem_cons.mpr ⟨by simpa using first, ?_⟩, ?_⟩
      · exact fun i inner => (agrees i inner).symm ▸ each i inner
      · simp [
          ← shifted,
          ← summed,
            List.map_congr_left agrees
        ]

/-- A draw from a total sums one draw from each lottery. -/
theorem
  exists_of_mem_support_total
    {Index : Type*}
    [Fintype Index]
    (parts : Index → Simplex V)
    (drawn : value ∈ (total parts).support)
  :
    ∃ values : Index → V,
    (∀ i, values i ∈ (parts i).support) ∧
    ∑ i, values i = value
  :=
    by
    obtain ⟨values, each, summed⟩ := exists_of_mem_support_sum parts _ (Finset.nodup_toList _) drawn
    exact ⟨values, fun i => each i (Finset.mem_toList.mpr (Finset.mem_univ i)),
      (Finset.sum_map_toList _ _).symm.trans summed⟩

end Simplex
