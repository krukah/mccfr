import Mccfr.Normal.Reward
namespace Normal.Reward

variable
  {Row : Type*}
  {Col : Type*}

/-- Every reward lies within `bound` of zero. -/
def
  Bounded
    (reward : Reward Row Col)
    (bound  : ℝ)
  :
    Prop
  :=
    ∀ h v, |reward h v| ≤ bound

end Normal.Reward
