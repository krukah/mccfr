import Mccfr.Game
namespace Game

variable
  {P : Type*}
  [DecidableEq P]

/-- A reward between two sides: `winner` is paid `amount`, and everyone else pays it. -/
def
  paid
    (winner : P)
    (amount : ℝ)
    (player : P)
  :
    ℝ
  :=
    if player = winner
    then amount
    else -amount

/-- Whoever is asked, the size of the payment is the amount. -/
theorem
  abs_paid
    (winner : P)
    (amount : ℝ)
    (player : P)
  :
    |paid winner amount player| = |amount|
  :=
    by
    rw [paid]
    split_ifs
    · rfl
    · exact abs_neg amount

end Game
