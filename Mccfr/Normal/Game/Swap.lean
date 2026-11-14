import Mccfr.Normal.Game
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
    keep        := game.flip
    flip        := game.keep
    zerosum v h := by linarith [game.zerosum h v]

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
    rfl

end Normal.Game
