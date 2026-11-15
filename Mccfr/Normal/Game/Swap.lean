import Mccfr.Normal.Game
namespace Normal.Game

variable
  {Row : Type*}
  {Col : Type*}

/-- The same game with the seats exchanged. -/
def
  swap
    (game : Game Row Col)
  :
    Game Col Row
  where
    keep        := game.flip
    flip        := game.keep
    zerosum v h := by linarith [game.zerosum h v]

theorem
  keep_swap
    (game : Game Row Col)
  :
    game.swap.keep = game.flip
  :=
    by
    rfl

theorem
  flip_swap
    (game : Game Row Col)
  :
    game.swap.flip = game.keep
  :=
    by
    rfl

end Normal.Game
