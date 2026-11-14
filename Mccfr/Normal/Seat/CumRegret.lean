import Mccfr.Normal.Seat
import Mccfr.Normal.View.Cfactual
import Mccfr.Regret.CumRegret
namespace Normal.Seat

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]

/-- The seat's regret after `epochs`. Rust: `Profile::cum_regret`. -/
noncomputable def
  cumRegret
    (seat   : Seat Hero Vill)
    (epochs : ℕ)
  :
    Weights Hero
  :=
    Regret.cumRegret seat.heros (fun t => seat.cfactual (seat.vills t)) epochs

/-- Any regret that starts at zero and adds each epoch's gain is the seat's regret. -/
theorem
  eq_cumRegret
    (seat   : Seat Hero Vill)
    (regret : ℕ → Weights Hero)
    (zero   : regret 0 = 0)
    (succ   : ∀ t, regret (t + 1) = regret t + Regret.gain (seat.heros t) (seat.cfactual (seat.vills t)))
    (epochs : ℕ)
  :
    regret epochs = seat.cumRegret epochs
  :=
    by
    exact Regret.eq_cumRegret seat.heros _ regret zero succ epochs

end Normal.Seat
