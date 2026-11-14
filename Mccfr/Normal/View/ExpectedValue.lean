import Mccfr.Normal.View.Cfactual
namespace Normal.View

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]

/-- Hero's payoff when both seats play. Rust: `Flow::expected_value`. -/
def
  expectedValue
    (view : View Hero Vill)
    (hero : Simplex Hero)
    (vill : Simplex Vill)
  :
    ℝ
  :=
    hero.density ⬝ᵥ view.cfactual vill

end Normal.View
