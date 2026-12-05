import Mccfr.Normal.Game
import Mccfr.Simplex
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
    row.density ⬝ᵥ Matrix.mulVec game col.density

end Normal.Game
