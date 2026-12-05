import Mccfr.Normal.Play
import Mccfr.Normal.Game.Cfactual
import Mccfr.Regret.CumRegret
namespace Normal.Play

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]

/-- The row seat's regret after `epochs`. Rust: `Profile::cum_regret`. -/
noncomputable def
  cumRegret
    (play   : Play Row Col)
    (epochs : ℕ)
  :
    Weights Row
  :=
    Regret.cumRegret play.rows (fun t => play.game.cfactual (play.cols t)) epochs

/-- Any regret that starts at zero and adds each epoch's gain is the row seat's regret. -/
theorem
  eq_cumRegret
    (play   : Play Row Col)
    (regret : ℕ → Weights Row)
    (zero   : regret 0 = 0)
    (succ   : ∀ t, regret (t + 1) = regret t + Regret.gain (play.rows t) (play.game.cfactual (play.cols t)))
    (epochs : ℕ)
  :
    regret epochs = play.cumRegret epochs
  :=
    by
    exact Regret.eq_cumRegret play.rows _ regret zero succ epochs

end Normal.Play
