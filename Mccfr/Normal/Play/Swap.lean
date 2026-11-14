import Mccfr.Normal.Game.Swap
import Mccfr.Normal.Play.Flip
namespace Normal.Play

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]

/-- The same play with the seats exchanged. -/
def
  swap
    (play : Play Hero Vill)
  :
    Play Vill Hero
  where
    toGame := play.toGame.swap
    heros  := play.vills
    vills  := play.heros

theorem
  keep_swap
    (play : Play Hero Vill)
  :
    play.swap.keep = play.flip
  :=
    by
    rfl

theorem
  flip_swap
    (play : Play Hero Vill)
  :
    play.swap.flip = play.keep
  :=
    by
    simp [
      flip,
      keep,
      swap,
      Game.flip_swap
    ]

end Normal.Play
