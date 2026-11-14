import Mccfr.Normal.Seat.Matched
import Mccfr.Regret.Blackwell
namespace Normal.Seat

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]
  [Nonempty Hero]

/-- A regret-matching seat's regret grows like `√epochs`. -/
theorem
  cumRegret_le
    (seat    : Seat Hero Vill)
    (matched : seat.Matched)
    {bound   : ℝ}
    (bounded : seat.Bounded bound)
    (epochs  : ℕ)
    (edge    : Hero)
  :
    seat.cumRegret epochs edge ≤ 2 * bound * √(Fintype.card Hero * epochs)
  :=
    by
    have spread := fun t => View.cfactual_sub_abs_le bounded (seat.vills t)
    exact Regret.cumRegret_le seat.heros _ matched spread epochs edge

end Normal.Seat
