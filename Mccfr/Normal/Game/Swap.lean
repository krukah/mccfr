import Mccfr.Normal.Game
namespace Normal.Game

variable
  {Row : Type*}
  {Col : Type*}

/-- The same game with the seats exchanged. -/
abbrev
  swap
    (game : Game Row Col)
  :
    Game Col Row
  :=
    game.flip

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
    simp [
      swap,
      flip,
      keep
    ]

end Normal.Game
