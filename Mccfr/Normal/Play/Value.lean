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
    play.flip.value epochs = -play.keep.value epochs
  :=
    by
    simp only [
      Seat.value,
      expectedValue_flip,
      Finset.sum_neg_distrib
    ]
    rfl

end Normal.Play
