import Mccfr.Normal.Play
import Mccfr.Normal.Seat
namespace Normal.Play

variable
  {Row : Type*}
  {Col : Type*}
  [CfrEdge Row]
  [CfrEdge Col]

/-- The play as the row player sees it. -/
abbrev
  keep
    (play : Play Row Col)
  :
    Seat Row Col
  where
    toView := play.game.keep
    rows   := play.rows
    cols   := play.cols

end Normal.Play
