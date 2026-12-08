import Mccfr.History
namespace Choice

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- One history extends a given past through at most one edge of an infoset. -/
theorem
  eq_of_suffix
    {info    : I}
    {former  : Menu info}
    {latter  : Menu info}
    {rest    : History I}
    {history : History I}
    (first   : (⟨info, former⟩ :: rest) <:+ history)
    (second  : (⟨info, latter⟩ :: rest) <:+ history)
  :
    former = latter
  :=
    by
    have nested := List.suffix_of_suffix_length_le first second (by simp)
    have same   := List.cons.inj (nested.eq_of_length (by simp))
    exact sigma_mk_injective same.1

end Choice
