import Mccfr.Game.Value
import Mccfr.Game.Leaves
namespace Game

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- Every leaf's rewards sum to zero across the players. -/
def
  Zerosum
    (game : Game I)
  :
    Prop
  :=
    game.Leaves fun reward => ∑ player, reward player = 0

/-- In a zero-sum game, the players' values sum to zero, whatever the strategy. -/
theorem
  sum_value_eq_zero
    (strategy : Strategy I)
    (game     : Game I)
    (zerosum  : game.Zerosum)
  :
    ∑ player, game.value strategy player = 0
  :=
    by
    induction game with
    | leaf reward =>
      exact zerosum
    | chance odds child previous =>
      simp only [value]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [
        ← Finset.mul_sum,
          previous e (zerosum e),
          mul_zero
      ]
    | choice info child previous =>
      simp only [value]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [
        ← Finset.mul_sum,
          previous a (zerosum a),
          mul_zero
      ]

end Game
