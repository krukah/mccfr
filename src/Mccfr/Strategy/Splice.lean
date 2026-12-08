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

/-- Deviating to the strategy already played changes nothing. -/
@[simp]
theorem
  splice_self
    (strategy : Strategy I)
    (player   : P)
  :
    strategy.splice strategy player = strategy
  :=
    by
    funext info
    simp [splice]

end Strategy
