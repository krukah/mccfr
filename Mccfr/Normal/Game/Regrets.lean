import Mccfr.Normal.Game
import Mccfr.Normal.View.Cfactual
import Mccfr.Regret.Current
import Mccfr.Regret.Gain
namespace Normal.Game

variable
  {Row : Type*}
  {Col : Type*}
  [CfrEdge Row]
  [CfrEdge Col]
  [Nonempty Row]
  [Nonempty Col]

/-- Both seats' regrets after `epochs` rounds of simultaneous regret matching. -/
noncomputable def
  regrets
    (game : Game Row Col)
  :
    ℕ → Weights Row × Weights Col
  | 0 =>
    (0, 0)
  | t + 1 =>
    let regret := game.regrets t
    let row    := Regret.current regret.1
    let col    := Regret.current regret.2
    (
      regret.1 + Regret.gain row (game.keep.cfactual col),
      regret.2 + Regret.gain col (game.flip.cfactual row)
    )

end Normal.Game
