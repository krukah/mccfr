import Mccfr.Strategy
namespace Strategy

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]

/-- `comparator` at the infosets of `player`, `strategy` at the rest. -/
def
  splice
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (player     : Player)
  :
    Strategy I
  :=
    fun info =>
      if Info.player info = player
      then comparator info
      else strategy info

end Strategy
