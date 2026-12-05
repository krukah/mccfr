import Mccfr.Form
import Mccfr.Strategy
namespace Form

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]

/-- Expected payoff to `seat` when every seat plays `strategy`. Rust: `Flow::expected_value`. -/
noncomputable def
  value
    (strategy : Strategy I)
    (seat     : Seat)
    (game     : Form I)
  :
    ℝ
  :=
    match game with
    | ending payoff =>
      seat.share payoff
    | chance odds child =>
      ∑ e, odds.density e * (child e).value strategy seat
    | choice info child =>
      ∑ a, (strategy info).density a * (child a).value strategy seat

end Form
