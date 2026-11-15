import Mccfr.Normal.Seat.CumRegret
import Mccfr.Regret.Current
namespace Normal.Seat

variable
  {Row : Type*}
  {Col : Type*}
  [CfrEdge Row]
  [CfrEdge Col]
  [Nonempty Row]

/-- The seat plays regret matching on its own regret. -/
def
  Matched
    (seat : Seat Row Col)
  :
    Prop
  :=
    ∀ t, seat.rows t = Regret.current (seat.cumRegret t)

end Normal.Seat
