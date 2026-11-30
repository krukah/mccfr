import Mccfr.Extensive
namespace Extensive

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]
  [Fintype Info]

/-- A seat's infosets. -/
def
  owned
    (seat : Fin 2)
  :
    Finset Info
  :=
    Finset.univ.filter fun info => CfrInfo.seat info = seat

end Extensive
