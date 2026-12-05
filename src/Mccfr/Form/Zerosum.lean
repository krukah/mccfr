import Mccfr.Form.Value
namespace Form

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]

/-- Zero-sum: player 1's value is player 0's, negated. -/
theorem
  value_one
    (strategy : Strategy I)
    (game     : Form I)
  :
     game.value strategy 1 =
    -game.value strategy 0
  :=
    by
    induction game with
    | ending payoff =>
      exact Player.share_one payoff
    | chance odds child previous =>
      simp [
        value,
        previous,
        Finset.sum_neg_distrib
      ]
    | choice info child previous =>
      simp [
        value,
        previous,
        Finset.sum_neg_distrib
      ]

/-- Zero-sum over a run of strategies: player 1's total value is player 0's, negated. -/
theorem
  sum_value_one
    (strategies : ℕ → Strategy I)
    (game       : Form I)
    (epochs     : ℕ)
  :
     ∑ t ∈ Finset.range epochs, game.value (strategies t) 1 =
    -∑ t ∈ Finset.range epochs, game.value (strategies t) 0
  :=
    by
    simp [
      value_one,
      Finset.sum_neg_distrib
    ]

end Form
