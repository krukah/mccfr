import Mccfr.State.Steps.Choice
namespace Choice

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]

/-- One history extends a given past through at most one edge of an infoset. -/
theorem
  eq_of_suffix
    {info    : Info}
    {former  : Menu info}
    {latter  : Menu info}
    {choices : List (Choice Info)}
    {history : List (Choice Info)}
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
