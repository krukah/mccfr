import Mccfr.Normal.Reward
import Mccfr.Simplex
namespace Normal.Reward

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]

/-- Row's reward when both players play. Rust: `Flow::expected_value`. -/
def
  expected
    (reward : Reward Row Col)
    (row    : Simplex Row)
    (col    : Simplex Col)
  :
    ℝ
  :=
    row.density ⬝ᵥ Matrix.mulVec reward col.density

end Normal.Reward
