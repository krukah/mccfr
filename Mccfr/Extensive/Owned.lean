import Mccfr.Extensive
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]
  [Fintype I]

/-- A seat's infosets. -/
def
  owned
    (seat : Fin 2)
  :
    Finset I
  :=
    Finset.univ.filter fun info => Info.seat info = seat

end Extensive
