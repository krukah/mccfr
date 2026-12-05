import Mccfr.Choice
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
    {choices : List (Choice I)}
    {history : List (Choice I)}
    (first   : (⟨info, former⟩ :: choices) <:+ history)
    (second  : (⟨info, latter⟩ :: choices) <:+ history)
  :
    former = latter
  :=
    by
    have nested := List.suffix_of_suffix_length_le first second (by simp)
    have same   := List.cons.inj (nested.eq_of_length (by simp))
    exact sigma_mk_injective same.1

end Choice
