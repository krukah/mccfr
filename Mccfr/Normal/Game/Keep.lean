import Mccfr.Normal.Game
import Mccfr.Normal.View
namespace Normal.Game

variable
  {Hero : Type*}
  {Vill : Type*}

/-- The game as the hero sees it. -/
def
  keep
    (game : Game Hero Vill)
  :
    View Hero Vill
  where
    payoff h v := game.payoff h v

end Normal.Game
