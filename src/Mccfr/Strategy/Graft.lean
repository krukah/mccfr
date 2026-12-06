import Mccfr.Strategy.Prunes
namespace Strategy

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [DecidableEq I]
  [DecidableEq E]

/-- `inside` at the infosets below `choice`, `strategy` at the rest. -/
def
  graft
    (inside   : Strategy I)
    (strategy : Strategy I)
    (past     : Past I)
    (choice   : Choice I)
  :
    Strategy I
  :=
    fun info =>
      if choice.Below past info
      then inside info
      else strategy info

theorem
  graft_of_not_below
    (inside   : Strategy I)
    (strategy : Strategy I)
    {past     : Past I}
    {choice   : Choice I}
    {info     : I}
    (outside  : ¬ choice.Below past info)
  :
    inside.graft strategy past choice info = strategy info
  :=
    ite_eq_right outside

end Strategy
