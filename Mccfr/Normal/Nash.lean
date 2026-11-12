import Mccfr.Normal.ExpectedValue

namespace Normal

variable {Hero Villain : Type*} [CfrEdge Hero] [CfrEdge Villain]

/-- No pair of deviations gains more than `epsilon`: an `epsilon`-Nash equilibrium. -/
def
  Nash
    (payoff : Hero → Villain → ℝ)
    (epsilon : ℝ)
    (hero : Policy Hero)
    (villain : Policy Villain)
  :
    Prop
  :=
    ∀ h v, expectedValue payoff h villain - expectedValue payoff hero v ≤ epsilon

end Normal
