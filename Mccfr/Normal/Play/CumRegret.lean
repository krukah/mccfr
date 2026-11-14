import Mccfr.Normal.Game.Cfactual
import Mccfr.Normal.Play
import Mccfr.Regret.CumRegret
namespace Normal.Play

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]

/-- The hero's regret after `epochs`. Rust: `Profile::cum_regret`. -/
noncomputable def
  cumRegret
    (play   : Play Hero Vill)
    (epochs : ℕ)
  :
    Weights Hero
  :=
    Regret.cumRegret play.heros (fun t => play.cfactual (play.vills t)) epochs

end Normal.Play
