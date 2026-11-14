import Mccfr.Normal.Game
namespace Normal.Game

variable
  {Hero : Type*}
  {Vill : Type*}

/-- The same game, seen from the vill's seat. -/
def
  flip
    (game : Game Hero Vill)
  :
    Game Vill Hero
  where
    payoff v h := -game.payoff h v

theorem
  flip_flip
    (game : Game Hero Vill)
  :
    game.flip.flip = game
  :=
    by
    simp [flip]

end Normal.Game
