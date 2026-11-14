import Mccfr.Normal.Game.Flip
import Mccfr.Normal.Game.Keep
namespace Normal.Game

variable
  {Hero : Type*}
  {Vill : Type*}

/-- The same game with the seats exchanged. -/
def
  swap
    (game : Game Hero Vill)
  :
    Game Vill Hero
  where
    payoff v h := -game.payoff h v

theorem
  keep_swap
    (game : Game Hero Vill)
  :
    game.swap.keep = game.flip
  :=
    by
    rfl

theorem
  flip_swap
    (game : Game Hero Vill)
  :
    game.swap.flip = game.keep
  :=
    by
    simp [
      flip,
      keep,
      swap
    ]

end Normal.Game
