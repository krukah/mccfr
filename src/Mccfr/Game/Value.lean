import Mccfr.Game
import Mccfr.Strategy
namespace Game

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- Expected reward to `player` when every player plays `strategy`. Rust: `Flow::expected_value`. -/
noncomputable def
  value
    (strategy : Strategy I)
    (player   : P)
    (game     : Game I)
  :
    ℝ
  :=
    match game with
    | leaf reward =>
      reward player
    | chance odds child =>
      ∑ e, odds.density e * (child e).value strategy player
    | choice info child =>
      ∑ a, (strategy info).density a * (child a).value strategy player

end Game
