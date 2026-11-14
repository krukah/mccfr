import Mccfr.Normal.Game.Flip
import Mccfr.Normal.Game.Keep
import Mccfr.Normal.View.Bounded
namespace Normal.Game

variable
  {Hero : Type*}
  {Vill : Type*}

/-- Every payoff lies within `bound` of zero. -/
def
  Bounded
    (game  : Game Hero Vill)
    (bound : ℝ)
  :
    Prop
  :=
    game.keep.Bounded bound

theorem
  Bounded.keep
    {game    : Game Hero Vill}
    {bound   : ℝ}
    (bounded : game.Bounded bound)
  :
    game.keep.Bounded bound
  :=
    by
    exact bounded

theorem
  Bounded.flip
    {game    : Game Hero Vill}
    {bound   : ℝ}
    (bounded : game.Bounded bound)
  :
    game.flip.Bounded bound
  :=
    by
    intro vill hero
    simp only [
      Game.flip,
      abs_neg
    ]
    exact bounded hero vill

end Normal.Game
