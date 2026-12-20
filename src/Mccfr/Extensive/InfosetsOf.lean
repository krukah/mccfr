import Mccfr.Extensive
namespace Extensive

variable
  [Info I E P]
  [Fintype I]

/-- A player's infosets. -/
def
  infosetsOf
    (player : P)
  :
    Finset I
  :=
    Finset.univ.filter fun info => Info.player info = player

end Extensive
