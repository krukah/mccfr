import Mccfr.Normal.Play
import Mccfr.Normal.Game.Cfactual
import Mccfr.Regret.CumRegret
namespace Normal.Play

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]

/-- The row player's regret after `epochs`. Rust: `Profile::cum_regret`. -/
noncomputable abbrev
  cumRegret
    (play   : Play Row Col)
    (epochs : ℕ)
  :
    Weights Row
  :=
    Regret.cumRegret play.rows (fun t => play.game.cfactual (play.cols t)) epochs

end Normal.Play
