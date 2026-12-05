import Mccfr.Normal.Game.Flip
import Mccfr.Normal.Play.Flip
namespace Normal.Play

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]

/-- The same play with the seats exchanged. -/
abbrev
  swap
    (play : Play Row Col)
  :
    Play Col Row
  where
    game := play.game.flip
    rows := play.cols
    cols := play.rows

theorem
  keep_swap
    (play : Play Row Col)
  :
    play.swap.keep = play.flip
  :=
    by
    rfl

theorem
  flip_swap
    (play : Play Row Col)
  :
    play.swap.flip = play.keep
  :=
    by
    simp only [
      flip,
      keep,
      Game.flip_flip
    ]

end Normal.Play
