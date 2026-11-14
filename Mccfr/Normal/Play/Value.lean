import Mccfr.Normal.Play.Flip
import Mccfr.Normal.Seat.Value
namespace Normal.Play

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]

theorem
  value_flip
    (play   : Play Hero Vill)
    (epochs : ℕ)
  :
     play.flip.value epochs =
    -play.keep.value epochs
  :=
    by
    rw [
        Seat.value,
        Seat.value,
      ← Finset.sum_neg_distrib
    ]
    exact Finset.sum_congr rfl fun t _ => play.expectedValue_flip (play.heros t) (play.vills t)

end Normal.Play
