import Mccfr.Strategy
namespace Strategy

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]

/-- `comparator` at the infosets of `seat`, `strategy` at the rest. -/
def
  splice
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (seat       : Fin 2)
  :
    Strategy I
  :=
    fun info =>
      if Info.seat info = seat
      then comparator info
      else strategy info

end Strategy
