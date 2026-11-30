import Mccfr.Normal.Seat
import Mccfr.Normal.View.Cfactual
import Mccfr.Regret.CumRegret
namespace Normal.Seat

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]

/-- The seat's regret after `epochs`. Rust: `Profile::cum_regret`. -/
noncomputable def
  cumRegret
    (seat   : Seat Row Col)
    (epochs : ℕ)
  :
    Weights Row
  :=
    Regret.cumRegret seat.rows (fun t => seat.view.cfactual (seat.cols t)) epochs

/-- Any regret that starts at zero and adds each epoch's gain is the seat's regret. -/
theorem
  eq_cumRegret
    (seat   : Seat Row Col)
    (regret : ℕ → Weights Row)
    (zero   : regret 0 = 0)
    (succ   : ∀ t, regret (t + 1) = regret t + Regret.gain (seat.rows t) (seat.view.cfactual (seat.cols t)))
    (epochs : ℕ)
  :
    regret epochs = seat.cumRegret epochs
  :=
    by
    exact Regret.eq_cumRegret seat.rows _ regret zero succ epochs

end Normal.Seat
