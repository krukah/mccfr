import Mccfr.Extensive
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [Fintype I]

/-- A player's infosets. -/
def
  myturn
    (player : P)
  :
    Finset I
  :=
    Finset.univ.filter fun info => Info.player info = player

end Extensive
