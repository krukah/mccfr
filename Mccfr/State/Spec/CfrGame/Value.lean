import Mccfr.State.Spec.CfrGame
import Mccfr.Strategy
namespace CfrGame

variable
  {Info : Type*}
  {Edge : Type*}
  [CfrEdge Edge]
  [CfrInfo Info Edge]

/-- Expected payoff to `seat` when every seat plays `strategy`. Rust: `Flow::expected_value`. -/
noncomputable def
  value
    (strategy : Strategy Info)
    (seat     : Fin 2)
    (game     : CfrGame Info)
  :
    ℝ
  :=
    match game with
    | ending payoff =>
      if seat = 0
      then payoff
      else -payoff
    | chance odds child =>
      ∑ e, odds.density e * (child e).value strategy seat
    | choice info child =>
      ∑ a, (strategy info).density a * (child a).value strategy seat

end CfrGame
