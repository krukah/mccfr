import Mccfr.Normal.Play
import Mccfr.Normal.Game.Cfactual
import Mccfr.Regret.Matched
namespace Normal.Play

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]
  [Nonempty Row]

/-- The row player plays regret matching on its own regret. -/
abbrev
  Matched
    (play : Play Row Col)
  :
    Prop
  :=
    Regret.Matched play.rows fun t => play.game.cfactual (play.cols t)

end Normal.Play
