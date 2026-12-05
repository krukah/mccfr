import Mccfr.Form.Value
namespace Form

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- Every ending's payoffs sum to zero across the players. -/
def
  Zerosum
    (game : Form I)
  :
    Prop
  :=
    match game with
    | ending payoff =>
      ∑ player, payoff player = 0
    | chance _ child =>
      ∀ e, (child e).Zerosum
    | choice _ child =>
      ∀ a, (child a).Zerosum

/-- In a zero-sum game, the players' values sum to zero, whatever the strategy. -/
theorem
  sum_value_eq_zero
    (strategy : Strategy I)
    (game     : Form I)
    (zerosum  : game.Zerosum)
  :
    ∑ player, game.value strategy player = 0
  :=
    by
    induction game with
    | ending payoff =>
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

end Form
