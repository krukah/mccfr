import Mathlib
import Style

/-- Who acts: one of the two players. -/
abbrev
  Seat
  :=
    Fin 2

namespace Seat

/-- Two seats: one distinct from a third seat is the other. -/
theorem
  eq_of_ne_of_ne
  :
    ∀ first second third : Seat, first ≠ third → third ≠ second → first = second
  :=
    by
    decide

/-- `seat`'s share of an ending that pays seat 0 `payoff`: zero-sum, so seat 1 pays it. -/
def
  share
    (seat   : Seat)
    (payoff : ℝ)
  :
    ℝ
  :=
    if seat = 0
    then payoff
    else -payoff

/-- Zero-sum: seat 1's share is seat 0's, negated. -/
theorem
  share_one
    (payoff : ℝ)
  :
     share 1 payoff =
    -share 0 payoff
  :=
    by
    simp [share]

theorem
  abs_share
    (seat   : Seat)
    (payoff : ℝ)
  :
    |seat.share payoff| = |payoff|
  :=
    by
    rw [share]
    split_ifs
    · rfl
    · exact abs_neg payoff

end Seat
