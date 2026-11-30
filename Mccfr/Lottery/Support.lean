import Mccfr.Lottery.Draw
import Mccfr.Lottery.Total
namespace Lottery

variable
  {Value : Type*}
  {Other : Type*}

/-- `value` is what some draw yields. -/
def
  Support
    (lottery : Lottery Value)
    (value   : Value)
  :
    Prop
  :=
    ∃ s, lottery.value s = value

theorem
  support_pure
    {value : Value}
    {other : Value}
    (drawn : (pure value).Support other)
  :
    other = value
  :=
    by
    obtain ⟨_, drawn⟩ := drawn
    exact drawn.symm

theorem
  support_bind
    {lottery : Lottery Value}
    {next    : Value → Lottery Other}
    {other   : Other}
    (drawn   : (lottery.bind next).Support other)
  :
    ∃ value, lottery.Support value ∧ (next value).Support other
  :=
    by
    obtain ⟨⟨s, t⟩, drawn⟩ := drawn
    exact ⟨lottery.value s, ⟨s, rfl⟩, ⟨t, drawn⟩⟩

/-- A draw from what a draw leads to is a draw from the bind. -/
theorem
  support_bind_of_support
    {lottery : Lottery Value}
    {next    : Value → Lottery Other}
    {value   : Value}
    {other   : Other}
    (first   : lottery.Support value)
    (second  : (next value).Support other)
  :
    (lottery.bind next).Support other
  :=
    by
    obtain ⟨s, rfl⟩ := first
    obtain ⟨r, rfl⟩ := second
    exact ⟨⟨s, r⟩, rfl⟩

theorem
  support_map
    {function : Value → Other}
    {lottery  : Lottery Value}
    {other    : Other}
    (drawn    : (lottery.map function).Support other)
  :
    ∃ value, lottery.Support value ∧ other = function value
  :=
    by
    obtain ⟨s, drawn⟩ := drawn
    exact ⟨lottery.value s, ⟨s, rfl⟩, drawn.symm⟩

/-- A draw after drawing an edge is a draw from that edge's lottery. -/
theorem
  support_bind_draw
    {Edge  : Type*}
    [Fintype Edge]
    {odds  : Simplex Edge}
    {next  : Edge → Lottery Other}
    {other : Other}
    (drawn : ((draw odds).bind next).Support other)
  :
    ∃ e, (next e).Support other
  :=
    by
    obtain ⟨e, _, drawn⟩ := support_bind drawn
    exact ⟨e, drawn⟩

variable
  [AddCommGroup Value]

/-- A draw from summed lotteries sums one draw from each listed lottery. -/
theorem
  support_sum
    {Index   : Type*}
    (parts   : Index → Lottery Value)
    (indices : List Index)
    (unique  : indices.Nodup)
    {value   : Value}
    (drawn   : (sum (indices.map parts)).Support value)
  :
    ∃ values : Index → Value,
    (∀ i ∈ indices, (parts i).Support (values i)) ∧
    value = (indices.map values).sum
  :=
    by
    classical
    induction indices generalizing value with
    | nil =>
      exact ⟨0, by simp, support_pure drawn⟩
    | cons index rest previous =>
      obtain ⟨head, first, tail⟩      := support_bind drawn
      obtain ⟨others, below, shifted⟩ := support_map tail
      obtain ⟨values, each, summed⟩   := previous (List.nodup_cons.mp unique).2 below
      have fresh := (List.nodup_cons.mp unique).1
      have kept : rest.map (Function.update values index head) = rest.map values :=
        List.map_congr_left fun i member => Function.update_of_ne (fun same : i = index => fresh (same ▸ member)) _ _
      refine ⟨Function.update values index head, ?_, ?_⟩
      · intro i member
        rcases List.mem_cons.mp member with same | inner
        · subst same
          simpa using first
        · rw [Function.update_of_ne (fun same : i = index => fresh (same ▸ inner))]
          exact each i inner
      · simp [shifted, summed, kept]

/-- A draw from a total sums one draw from each lottery. -/
theorem
  support_total
    {Index : Type*}
    [Fintype Index]
    (parts : Index → Lottery Value)
    {value : Value}
    (drawn : (total parts).Support value)
  :
    ∃ values : Index → Value,
    (∀ i, (parts i).Support (values i)) ∧
    value = ∑ i, values i
  :=
    by
    obtain ⟨values, each, summed⟩ := support_sum parts _ (Finset.nodup_toList _) drawn
    refine ⟨values, fun i => each i (Finset.mem_toList.mpr (Finset.mem_univ i)), ?_⟩
    rw [summed]
    exact Finset.sum_map_toList _ _

end Lottery
