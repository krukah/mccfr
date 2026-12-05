import Mccfr.Normal.View
namespace Normal.View

variable
  {Row : Type*}
  {Col : Type*}

/-- Every payoff lies within `bound` of zero. -/
def
  Bounded
    (view  : View Row Col)
    (bound : ℝ)
  :
    Prop
  :=
    ∀ h v, |view h v| ≤ bound

end Normal.View
