import Mccfr.Normal.Game.Flip
import Mccfr.Normal.Game.Keep
import Mccfr.Normal.View.Cfactual
import Mccfr.Regret.Gain
import Mccfr.Regret.IteratedStrategy
namespace Normal.Game

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]
  [Nonempty Hero]
  [Nonempty Vill]

/-- Both seats' regrets after `epochs` rounds of simultaneous regret matching. -/
noncomputable def
  regrets
    (game : Game Hero Vill)
  :
    ℕ → Weights Hero × Weights Vill
  | 0 =>
    (0, 0)
  | t + 1 =>
    let regret := game.regrets t
    let hero := Regret.iteratedStrategy regret.1
    let vill := Regret.iteratedStrategy regret.2
    (
      regret.1 + Regret.gain hero (game.keep.cfactual vill),
      regret.2 + Regret.gain vill (game.flip.cfactual hero)
    )

end Normal.Game
