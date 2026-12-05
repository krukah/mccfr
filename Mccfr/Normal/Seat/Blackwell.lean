import Mccfr.Normal.Seat.Matched
import Mccfr.Regret.Blackwell
namespace Normal.Seat

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]
  [Nonempty Row]

/-- A regret-matching seat's regret grows like `√epochs`. -/
theorem
  cumRegret_le
    (seat    : Seat Row Col)
    (matched : seat.Matched)
    {bound   : ℝ}
    (bounded : seat.view.Bounded bound)
    (epochs  : ℕ)
    (edge    : Row)
  :
    seat.cumRegret epochs edge ≤ 2 * bound * √(Fintype.card Row * epochs)
  :=
    by
    have spread := fun t => View.diam_range_cfactual_le bounded (seat.cols t)
    exact Regret.cumRegret_le seat.rows _ matched spread epochs edge

end Normal.Seat
