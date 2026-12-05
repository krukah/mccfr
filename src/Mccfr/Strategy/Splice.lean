import Mccfr.Strategy
namespace Strategy

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- `comparator` at the infosets of `player`, `strategy` at the rest. -/
def
  splice
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (player     : P)
  :
    Strategy I
  :=
    fun info =>
      if Info.player info = player
      then comparator info
      else strategy info

end Strategy
