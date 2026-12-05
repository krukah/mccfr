import Mccfr.Lottery.Draw
import Mccfr.Lottery.Total
namespace Lottery

variable
  {Value : Type*}
  {Other : Type*}

/-- What some draw yields: the values of positive weight, Mathlib's `Function.support`. -/
def
  support
    (lottery : Lottery Value)
  :
    Set Value
  :=
    Function.support lottery.weights

@[simp]
theorem
  mem_support
    {lottery : Lottery Value}
    {value   : Value}
  :
    value ∈ lottery.support ↔ lottery.weights value ≠ 0
  :=
    Iff.rfl

theorem
  eq_of_mem_support_pure
    {value : Value}
    {other : Value}
    (drawn : other ∈ (pure value).support)
  :
    other = value
  :=
    by
    by_contra apart
    exact drawn (by simp [pure, Ne.symm apart])

/-- A pure lottery yields its value. -/
theorem
  mem_support_pure_self
    (value : Value)
  :
    value ∈ (pure value).support
  :=
    by
    simp [
      pure
    ]

theorem
  exists_of_mem_support_bind
    {lottery : Lottery Value}
    {next    : Value → Lottery Other}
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
    {lottery : Lottery Value}
    {next    : Value → Lottery Other}
    {value   : Value}
    {other   : Other}
    (first   : value ∈ lottery.support)
    (second  : other ∈ (next value).support)
  :
    other ∈ (lottery.bind next).support
  :=
    by
    rw [mem_support] at first second
    rw [
      mem_support,
      weights_bind,
      Finsupp.sum,
      Finsupp.finsetSum_apply
    ]
    have term     : ∀ v, (lottery.weights v • (next v).weights) other =
        lottery.weights v * (next v).weights other := fun v => by
      rw [
        Finsupp.smul_apply,
        smul_eq_mul
      ]
    have positive : 0 < (lottery.weights value • (next value).weights) other := by
      rw [term]
      exact mul_pos
        (lt_of_le_of_ne (Convexity.StdSimplex.weights_nonneg value) (Ne.symm first))
        (lt_of_le_of_ne (Convexity.StdSimplex.weights_nonneg other) (Ne.symm second))
    refine ne_of_gt (lt_of_lt_of_le positive (Finset.single_le_sum (f := fun v =>
      (lottery.weights v • (next v).weights) other) (fun v _ => ?_) (Finsupp.mem_support_iff.mpr first)))
    rw [term]
    exact mul_nonneg (Convexity.StdSimplex.weights_nonneg v) (Convexity.StdSimplex.weights_nonneg other)

theorem
  exists_of_mem_support_map
    {function : Value → Other}
    {lottery  : Lottery Value}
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
    {Edge  : Type*}
    [Fintype Edge]
    {odds  : Simplex Edge}
    {next  : Edge → Lottery Other}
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
    {values : Index → Value}
    {index  : Index}
    {head   : Value}
    (fresh  : index ∉ rest)
  :
    rest.map (Function.update values index head) = rest.map values
  :=
    List.map_congr_left fun _ inner => Function.update_of_ne (ne_of_mem_of_not_mem inner fresh) head values

variable
  [AddCommGroup Value]

/-- A draw from summed lotteries sums one draw from each listed lottery. -/
theorem
  exists_of_mem_support_sum
    {Index   : Type*}
    (parts   : Index → Lottery Value)
    (indices : List Index)
    (unique  : indices.Nodup)
    {value   : Value}
    (drawn   : value ∈ (sum (indices.map parts)).support)
  :
    ∃ values : Index → Value,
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
    (parts : Index → Lottery Value)
    {value : Value}
    (drawn : value ∈ (total parts).support)
  :
    ∃ values : Index → Value,
    (∀ i, values i ∈ (parts i).support) ∧
    value = ∑ i, values i
  :=
    by
    obtain ⟨values, each, summed⟩ := exists_of_mem_support_sum parts _ (Finset.nodup_toList _) drawn
    refine ⟨values, fun i => each i (Finset.mem_toList.mpr (Finset.mem_univ i)), ?_⟩
    rw [summed]
    exact Finset.sum_map_toList _ _

end Lottery
