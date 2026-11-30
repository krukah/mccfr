import Mccfr.State.Steps.Choice
namespace Choice

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]

/-- A history `seat` can have: its own choices, each made at an infoset whose past is the rest. -/
def
  Valid
    (past    : Info → List (Choice Info))
    (seat    : Fin 2)
    (choices : List (Choice Info))
  :
    Prop
  :=
    match choices with
    | []             => True
    | choice :: rest => CfrInfo.seat choice.1 = seat ∧ rest = past choice.1 ∧ Valid past seat rest

end Choice
