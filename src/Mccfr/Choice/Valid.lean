import Mccfr.Choice
namespace Choice

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]

/-- A history `player` can have: its own choices, each made at an infoset whose past is the rest. -/
def
  Valid
    (past    : I → List (Choice I))
    (player  : Player)
    (choices : List (Choice I))
  :
    Prop
  :=
    match choices with
    | []             => True
    | choice :: rest => Info.player choice.1 = player ∧ rest = past choice.1 ∧ Valid past player rest

end Choice
