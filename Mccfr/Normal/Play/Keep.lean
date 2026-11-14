import Mccfr.Normal.Play
import Mccfr.Normal.Seat
namespace Normal.Play

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]

/-- The play as the hero sees it. -/
abbrev
  keep
    (play : Play Hero Vill)
  :
    Seat Hero Vill
  where
    toView := play.game.keep
    heros  := play.heros
    vills  := play.vills

end Normal.Play
