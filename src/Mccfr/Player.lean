import Mathlib
import Style

/-- Who acts: one of the two players. -/
abbrev
  Player
  :=
    Fin 2

namespace Player

/-- Two players: one distinct from a third player is the other. -/
theorem
  eq_of_ne_of_ne
  :
    ∀ first second third : Player, first ≠ third → third ≠ second → first = second
  :=
    by
    decide

/-- `player`'s share of an ending that pays player 0 `payoff`: zero-sum, so player 1 pays it. -/
def
  share
    (player : Player)
    (payoff : ℝ)
  :
    ℝ
  :=
    if player = 0
    then payoff
    else -payoff

/-- Zero-sum: player 1's share is player 0's, negated. -/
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
    (player : Player)
    (payoff : ℝ)
  :
    |player.share payoff| = |payoff|
  :=
    by
    rw [share]
    split_ifs
    · rfl
    · exact abs_neg payoff

end Player
