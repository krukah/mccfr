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
    ∀ row col, |reward row col| ≤ bound

end Normal.Reward
