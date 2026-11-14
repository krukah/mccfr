import Mccfr.Normal.Game
namespace Normal.Game

variable
  {Hero : Type*}
  {Vill : Type*}

/-- The same game, seen from the hero's seat. -/
abbrev
  keep
    (game : Game Hero Vill)
  :
    Game Hero Vill
  :=
    game

end Normal.Game
