import Mccfr.Normal.Game.Expected
import Mccfr.Normal.Play.Keep
namespace Normal.Play

variable
  {Row : Type*}
  {Col : Type*}
  [CfrEdge Row]
  [CfrEdge Col]

/-- The play as the column player sees it. -/
abbrev
  flip
    (play : Play Row Col)
  :
    Seat Col Row
  where
    toView := play.game.flip
    rows   := play.cols
    cols   := play.rows

theorem
  expected_flip
    (play : Play Row Col)
    (row  : Simplex Row)
    (col  : Simplex Col)
  :
     play.flip.expected col row =
    -play.keep.expected row col
  :=
    by
    exact play.game.expected_flip row col

end Normal.Play
