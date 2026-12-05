import Mccfr.Normal.Game.Cfactual
namespace Normal.Game

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]

/-- Row's payoff when both players play. Rust: `Flow::expected_value`. -/
def
  expected
    (game : Game Row Col)
    (row  : Simplex Row)
    (col  : Simplex Col)
  :
    ℝ
  :=
    row.density ⬝ᵥ game.cfactual col

end Normal.Game
