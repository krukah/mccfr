import Mccfr.Normal.Game
import Mccfr.Normal.View
namespace Normal.Game

variable
  {Hero : Type*}
  {Vill : Type*}

/-- The game as the vill sees it. -/
def
  flip
    (game : Game Hero Vill)
  :
    View Vill Hero
  where
    payoff v h := -game.payoff h v

end Normal.Game
