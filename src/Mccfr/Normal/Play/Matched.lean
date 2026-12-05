import Mccfr.Normal.Play.CumRegret
import Mccfr.Regret.Current
namespace Normal.Play

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]
  [Nonempty Row]

/-- The row player plays regret matching on its own regret. -/
def
  Matched
    (play : Play Row Col)
  :
    Prop
  :=
    ∀ t, play.rows t = Regret.current (play.cumRegret t)

end Normal.Play
