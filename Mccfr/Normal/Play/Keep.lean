import Mccfr.Normal.Game.Keep
import Mccfr.Normal.Play
namespace Normal.Play

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]

/-- The same play, seen from the hero's seat. -/
abbrev
  keep
    (play : Play Hero Vill)
  :
    Play Hero Vill
  :=
    play

end Normal.Play
