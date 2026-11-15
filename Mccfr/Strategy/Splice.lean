import Mccfr.Strategy
namespace Strategy

variable
  {Info : Type*}
  {Edge : Type*}
  [CfrEdge Edge]
  [CfrInfo Info Edge]

/-- `comparator` at the infosets of `seat`, `strategy` at the rest. -/
def
  splice
    (comparator : Strategy Info)
    (strategy   : Strategy Info)
    (seat       : Fin 2)
  :
    Strategy Info
  :=
    fun info =>
      if CfrInfo.seat info = seat
      then comparator info
      else strategy info

end Strategy
