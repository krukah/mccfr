import Mccfr.Normal.Game.Swap
import Mccfr.Normal.Play.Flip
namespace Normal.Play

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]

/-- The same play with the seats exchanged. -/
abbrev
  swap
    (play : Play Hero Vill)
  :
    Play Vill Hero
  where
    game   := play.game.swap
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
    rfl

end Normal.Play
