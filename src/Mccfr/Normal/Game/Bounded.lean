import Mccfr.Normal.Game
namespace Normal.Game

variable
  {Row : Type*}
  {Col : Type*}

/-- Every entry of the game lies within `bound` of zero. -/
def
  Bounded
    (game  : Game Row Col)
    (bound : ℝ)
  :
    Prop
  :=
    ∀ h v, |game h v| ≤ bound

end Normal.Game
