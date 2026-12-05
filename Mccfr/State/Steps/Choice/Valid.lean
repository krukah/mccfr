import Mccfr.State.Steps.Choice
namespace Choice

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]

/-- A history `seat` can have: its own choices, each made at an infoset whose past is the rest. -/
def
  Valid
    (past    : I → List (Choice I))
    (seat    : Fin 2)
    (choices : List (Choice I))
  :
    Prop
  :=
    match choices with
    | []             => True
    | choice :: rest => Info.seat choice.1 = seat ∧ rest = past choice.1 ∧ Valid past seat rest

end Choice
