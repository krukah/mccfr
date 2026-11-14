import Mccfr.Normal.Play.CumRegret
import Mccfr.Regret.IteratedStrategy
namespace Normal.Play

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]
  [Nonempty Hero]

/-- The hero plays regret matching on its own regret. -/
def
  Matched
    (play : Play Hero Vill)
  :
    Prop
  :=
    ∀ t, play.heros t = Regret.iteratedStrategy (play.cumRegret t)

end Normal.Play
