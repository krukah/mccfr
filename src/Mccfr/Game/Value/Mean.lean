import Mccfr.Game.Value
import Mccfr.Simplex.Mean
namespace Game

variable
  [Info I E P]
  (strategy : Strategy I)
  (player   : P)

/-- A chance node is worth what its children are, on average over its odds. -/
theorem
  value_roll
    (odds  : Simplex E)
    (child : E → Game I)
  :
    (roll odds child).value strategy player = odds.mean fun e => (child e).value strategy player
  :=
    odds.density_dotProduct _

/-- A choice is worth what its children are, on average over the strategy's policy there. -/
theorem
  value_move
    (info  : I)
    (child : Menu info → Game I)
  :
    (move info child).value strategy player = (strategy info).mean fun a => (child a).value strategy player
  :=
    (strategy info).density_dotProduct _

end Game
