import Mccfr.Past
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

/-- A history `player` can have: its own choices, each made at an infoset whose past is the rest. -/
def
  Valid
    (past    : Past I)
    (player  : P)
    (choices : List (Choice I))
  :
    Prop
  :=
    match choices with
    | []             => True
    | choice :: rest => Info.player choice.1 = player ∧ rest = past choice.1 ∧ Valid past player rest

end Choice
