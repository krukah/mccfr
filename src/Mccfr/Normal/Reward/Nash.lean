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
    ∀ row' col',
      reward.expected      row' col +
      reward.flip.expected col' row ≤
      epsilon

end Normal.Reward
