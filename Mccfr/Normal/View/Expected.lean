import Mccfr.Normal.View.Cfactual
namespace Normal.View

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]

/-- Row's payoff when both seats play. Rust: `Flow::expected_value`. -/
def
  expected
    (view : View Row Col)
    (row  : Simplex Row)
    (col  : Simplex Col)
  :
    ℝ
  :=
    row.density ⬝ᵥ view.cfactual col

end Normal.View
