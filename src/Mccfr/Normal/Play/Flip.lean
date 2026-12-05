import Mccfr.Normal.Game.Flip
import Mccfr.Normal.Play
namespace Normal.Play

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]

/-- The play from the column player's side. -/
abbrev
  flip
    (play : Play Row Col)
  :
    Play Col Row
  where
    game := play.game.flip
    rows := play.cols
    cols := play.rows

theorem
  flip_flip
    (play : Play Row Col)
  :
    play.flip.flip = play
  :=
    by
    obtain ⟨game, rows, cols⟩ := play
    simp only [
      flip,
      Game.flip_flip
    ]

end Normal.Play
