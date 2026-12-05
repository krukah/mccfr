import Mccfr.Normal.Game.Expected
import Mccfr.Normal.Play.Keep
namespace Normal.Play

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]

/-- The play as the column player sees it. -/
abbrev
  flip
    (play : Play Row Col)
  :
    Seat Col Row
  where
    view   := play.game.flip
    rows   := play.cols
    cols   := play.rows

theorem
  expected_flip
    (play : Play Row Col)
    (row  : Simplex Row)
    (col  : Simplex Col)
  :
     play.flip.view.expected col row =
    -play.keep.view.expected row col
  :=
    by
    exact play.game.expected_flip row col

end Normal.Play
