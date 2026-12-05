import Mccfr.Extensive
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]
  [Fintype I]

/-- A player's infosets. -/
def
  myturn
    (player : Player)
  :
    Finset I
  :=
    Finset.univ.filter fun info => Info.player info = player

end Extensive
