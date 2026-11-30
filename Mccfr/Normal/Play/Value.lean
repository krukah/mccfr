import Mccfr.Normal.Play.Flip
import Mccfr.Normal.Seat.Value
namespace Normal.Play

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]

theorem
  value_flip
    (play   : Play Row Col)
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
    exact Finset.sum_congr rfl fun t _ => play.expected_flip (play.rows t) (play.cols t)

end Normal.Play
