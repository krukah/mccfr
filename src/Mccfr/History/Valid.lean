import Mccfr.Past
namespace History

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- A history `player` can have: its own history, each made at an infoset whose past is the rest. -/
def
  Valid
    (past    : Past I)
    (player  : P)
    (history : History I)
  :
    Prop
  :=
    match history with
    | []             => True
    | choice :: rest => Info.player choice.1 = player ∧ rest = past choice.1 ∧ Valid past player rest

end History
