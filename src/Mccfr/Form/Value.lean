import Mccfr.Form
import Mccfr.Strategy
namespace Form

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]

/-- Expected payoff to `player` when every player plays `strategy`. Rust: `Flow::expected_value`. -/
noncomputable def
  value
    (strategy : Strategy I)
    (player   : Player)
    (game     : Form I)
  :
    ℝ
  :=
    match game with
    | ending payoff =>
      player.share payoff
    | chance odds child =>
      ∑ e, odds.density e * (child e).value strategy player
    | choice info child =>
      ∑ a, (strategy info).density a * (child a).value strategy player

end Form
