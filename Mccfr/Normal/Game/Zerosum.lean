import Mccfr.Normal.Game
namespace Normal.Game

variable
  {Hero : Type*}
  {Vill : Type*}

/-- The vill's payoff is the hero's, negated. -/
theorem
  flip_payoff
    (game : Game Hero Vill)
    (hero : Hero)
    (vill : Vill)
  :
     game.flip.payoff vill hero =
    -game.keep.payoff hero vill
  :=
    by
    linarith [game.zerosum hero vill]

end Normal.Game
