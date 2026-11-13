import Mccfr.Normal.ExpectedValue

namespace Normal

variable {Hero Vill : Type*} [CfrEdge Hero] [CfrEdge Vill]

/-- No pair of deviations gains more than `epsilon`: an `epsilon`-Nash equilibrium. -/
def
  Nash
    (payoff : Hero → Vill → ℝ)
    (epsilon : ℝ)
    (hero : Policy Hero)
    (vill : Policy Vill)
  :
    Prop
  :=
    ∀ h v, expectedValue payoff h vill - expectedValue payoff hero v ≤ epsilon

end Normal
