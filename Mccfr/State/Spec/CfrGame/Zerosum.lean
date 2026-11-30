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
      simp [value, previous, Finset.sum_neg_distrib]
    | choice info child previous =>
      simp [value, previous, Finset.sum_neg_distrib]

end CfrGame
