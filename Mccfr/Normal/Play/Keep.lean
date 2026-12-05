import Mccfr.Normal.Play
import Mccfr.Normal.Seat
namespace Normal.Play

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]

/-- The play as the row player sees it. -/
abbrev
  keep
    (play : Play Row Col)
  :
    Seat Row Col
  where
    view   := play.game.keep
    rows   := play.rows
    cols   := play.cols

end Normal.Play
