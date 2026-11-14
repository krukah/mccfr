import Mccfr.Normal.ExpectedValue
namespace Normal
variable {Hero Vill : Type*} [CfrEdge Hero] [CfrEdge Vill]

/-- No pair of deviations gains more than `epsilon`. -/
def
  Nash
    (payoff : Hero → Vill → ℝ)
    (epsilon : ℝ)
    (hero : Simplex Hero)
    (vill : Simplex Vill)
  :
    Prop
  :=
    ∀ h v, expectedValue payoff h vill - expectedValue payoff hero v ≤ epsilon

end Normal
