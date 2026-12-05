import Mccfr.Normal.Seat.CumRegret
import Mccfr.Normal.View.Expected
namespace Normal.Seat

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]

/-- The seat's total value over the first `epochs`. -/
def
  value
    (seat   : Seat Row Col)
    (epochs : ℕ)
  :
    ℝ
  :=
    ∑ t ∈ Finset.range epochs, seat.view.expected (seat.rows t) (seat.cols t)

/-- Regret is total edge value minus total policy value. -/
theorem
  cumRegret_eq_sum_sub_value
    (seat   : Seat Row Col)
    (epochs : ℕ)
    (edge   : Row)
  :
    seat.cumRegret epochs edge =
    ∑ t ∈ Finset.range epochs, seat.view.cfactual (seat.cols t) edge - seat.value epochs
  :=
    by
    simp only [
      cumRegret,
      Regret.cumRegret,
      Regret.gain,
      value,
      View.expected,
      Finset.sum_apply,
      Finset.sum_sub_distrib
    ]

end Normal.Seat
