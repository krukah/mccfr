import Mccfr.State.Spec.CfrGame.Value
namespace CfrGame

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]

/-- Zero-sum: seat 1's value is seat 0's, negated. -/
theorem
  value_one
    (strategy : Strategy Info)
    (game     : CfrGame Info)
  :
     game.value strategy 1 =
    -game.value strategy 0
  :=
    by
    induction game with
    | ending payoff =>
      simp [value]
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

/-- Zero-sum over a run of strategies: seat 1's total value is seat 0's, negated. -/
theorem
  sum_value_one
    (strategies : ℕ → Strategy Info)
    (game       : CfrGame Info)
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

end CfrGame
