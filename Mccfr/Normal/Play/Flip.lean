import Mccfr.Normal.Game.ExpectedValue
import Mccfr.Normal.Play.Keep
namespace Normal.Play

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]

/-- The play as the vill sees it. -/
def
  flip
    (play : Play Hero Vill)
  :
    Seat Vill Hero
  where
    toView := play.toGame.flip
    heros  := play.vills
    vills  := play.heros

theorem
  expectedValue_flip
    (play : Play Hero Vill)
    (hero : Simplex Hero)
    (vill : Simplex Vill)
  :
    play.flip.expectedValue vill hero = -play.keep.expectedValue hero vill
  :=
    by
    exact play.toGame.expectedValue_flip hero vill

end Normal.Play
