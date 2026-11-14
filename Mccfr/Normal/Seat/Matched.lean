import Mccfr.Normal.Seat.CumRegret
import Mccfr.Regret.IteratedStrategy
namespace Normal.Seat

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]
  [Nonempty Hero]

/-- The seat plays regret matching on its own regret. -/
def
  Matched
    (seat : Seat Hero Vill)
  :
    Prop
  :=
    ∀ t, seat.heros t = Regret.iteratedStrategy (seat.cumRegret t)

end Normal.Seat
