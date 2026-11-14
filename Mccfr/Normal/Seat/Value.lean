import Mccfr.Normal.Seat.CumRegret
import Mccfr.Normal.View.ExpectedValue
namespace Normal.Seat

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]

/-- The seat's total value over the first `epochs`. -/
def
  value
    (seat   : Seat Hero Vill)
    (epochs : ℕ)
  :
    ℝ
  :=
    ∑ t ∈ Finset.range epochs, seat.expectedValue (seat.heros t) (seat.vills t)

/-- Regret is total edge value minus total policy value. -/
theorem
  cumRegret_eq
    (seat   : Seat Hero Vill)
    (epochs : ℕ)
    (edge   : Hero)
  :
    seat.cumRegret epochs edge =
    ∑ t ∈ Finset.range epochs, seat.cfactual (seat.vills t) edge - seat.value epochs
  :=
    by
    simp only [
      cumRegret,
      Regret.cumRegret,
      Regret.gain,
      value,
      View.expectedValue,
      Finset.sum_apply,
      Finset.sum_sub_distrib
    ]

end Normal.Seat
