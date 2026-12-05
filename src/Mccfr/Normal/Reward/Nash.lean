import Mccfr.Normal.Reward
import Mccfr.Normal.Reward.Flip
namespace Normal.Reward

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]

/-- Both players' best deviations together gain at most `epsilon`. -/
def
  IsNash
    (reward  : Reward Row Col)
    (epsilon : ℝ)
    (row     : Simplex Row)
    (col     : Simplex Col)
  :
    Prop
  :=
    ∀ h v,
      reward.expected h col +
      reward.flip.expected v row ≤
      epsilon

end Normal.Reward
