import Mccfr.Game.Gather
import Mccfr.Game.Value
import Mccfr.Strategy.Splice
import Mccfr.Table
namespace Game

variable
  [Info I E P]

/-- At `player`'s infosets: what each edge wins over the strategy's own play if the player then goes on with
`onward`, against the others' `strategy` and weighted by their reach: their range, hand by hand. -/
noncomputable abbrev
  localGain
    (onward   : Strategy I)
    (strategy : Strategy I)
    (player   : P)
    (reach    : ℝ)
    (game     : Game I)
  :
    Table I
  :=
    game.gather
      (fun info child reach a =>
        reach * ((child a).value (onward.splice strategy player) player - (move info child).value strategy player))
      strategy player reach

end Game
