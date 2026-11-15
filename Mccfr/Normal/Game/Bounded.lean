import Mccfr.Normal.Game.Zerosum
import Mccfr.Normal.View.Bounded
namespace Normal.Game

variable
  {Row : Type*}
  {Col : Type*}

/-- Every payoff lies within `bound` of zero. -/
def
  Bounded
    (game  : Game Row Col)
    (bound : ℝ)
  :
    Prop
  :=
    game.keep.Bounded bound

theorem
  Bounded.keep
    {game    : Game Row Col}
    {bound   : ℝ}
    (bounded : game.Bounded bound)
  :
    game.keep.Bounded bound
  :=
    by
    exact bounded

theorem
  Bounded.flip
    {game    : Game Row Col}
    {bound   : ℝ}
    (bounded : game.Bounded bound)
  :
    game.flip.Bounded bound
  :=
    by
    intro col row
    rw [
      flip_payoff,
      abs_neg
    ]
    exact bounded row col

end Normal.Game
