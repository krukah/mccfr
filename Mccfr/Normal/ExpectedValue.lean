import Mccfr.Normal.Cfactual
import Mccfr.Normal.Flip
namespace Normal
variable {Hero Vill : Type*} [CfrEdge Hero] [CfrEdge Vill]

/-- Hero's payoff when both seats play. Rust: `Flow::expected_value`. -/
def
  expectedValue
    (payoff : Hero → Vill → ℝ)
    (hero : Simplex Hero)
    (vill : Simplex Vill)
  :
    ℝ
  :=
    hero.density ⬝ᵥ cfactual payoff vill

-- Exercise: `simp only [expectedValue, cfactual, flip, dotProduct, Finset.mul_sum]`; `Finset.sum_comm`; `mul_left_comm`
theorem
  expectedValue_flip
    (payoff : Hero → Vill → ℝ)
    (hero : Simplex Hero)
    (vill : Simplex Vill)
  :
    expectedValue (flip payoff) vill hero = -expectedValue payoff hero vill
  :=
    by
    sorry

end Normal
