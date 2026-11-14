import Mccfr.Normal.Game.ExpectedValue
import Mccfr.Normal.Play.Keep
namespace Normal.Play

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]

/-- The same play, seen from the vill's seat. -/
def
  flip
    (play : Play Hero Vill)
  :
    Play Vill Hero
  where
    toGame := play.toGame.flip
    heros  := play.vills
    vills  := play.heros

theorem
  flip_flip
    (play : Play Hero Vill)
  :
    play.flip.flip = play.keep
  :=
    by
    simp only [
      flip,
      Game.flip_flip
    ]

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
