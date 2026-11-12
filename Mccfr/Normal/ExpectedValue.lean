import Mccfr.Normal.Cfactual
import Mccfr.Normal.Flip

namespace Normal

variable {Hero Villain : Type*} [CfrEdge Hero] [CfrEdge Villain]

/-- The hero's payoff when both seats play their policies. Rust: `Flow::expected_value`. -/
def
  expectedValue
    (payoff : Hero → Villain → ℝ)
    (hero : Policy Hero)
    (villain : Policy Villain)
  :
    ℝ
  :=
    hero ⬝ᵥ cfactual payoff villain

-- Exercise: `simp only [expectedValue, cfactual, flip, dotProduct, Finset.mul_sum]`; `Finset.sum_comm`; `mul_left_comm`
theorem
  expectedValue_flip
    (payoff : Hero → Villain → ℝ)
    (hero : Policy Hero)
    (villain : Policy Villain)
  :
    expectedValue (flip payoff) villain hero = -expectedValue payoff hero villain
  :=
    by
    sorry

end Normal
