import Mccfr.Game.Value
import Mccfr.Trunk.Arrival
namespace Trunk

variable
  [Info I E P]
  {S : Type*}
  [Fintype S]

/-- A sum of averages is the average of the sums. -/
theorem
  sum_mul_add_dotProduct
    {Index   : Type*}
    [Fintype Index]
    (weights : Index → ℝ)
    (missed  : Index → ℝ)
    (arrival : Index → Weights S)
    (values  : Weights S)
  :
    ∑ i, weights i * (missed i + arrival i ⬝ᵥ values) =
    ∑ i, weights i * missed i + (∑ i, weights i • arrival i) ⬝ᵥ values
  :=
    by
    simp only [
      mul_add,
      Finset.sum_add_distrib,
      sum_dotProduct,
      smul_dotProduct,
      smul_eq_mul
    ]

/-- The whole game is worth what it is worth if nothing is paid past the cut, plus what every state there is worth, as
often as play comes to it. -/
theorem
  value_whole
    [DecidableEq S]
    (strategy : Strategy I)
    (player   : P)
    (rest     : S → Game I)
    (trunk    : Trunk I S)
  :
    (trunk.whole rest).value strategy player =
    (trunk.whole fun _ => .leaf 0).value strategy player +
    trunk.arrival strategy ⬝ᵥ fun state => (rest state).value strategy player
  :=
    by
    induction trunk with
    | leaf _ =>
      simp [whole, arrival]
    | roll _ _ previous | move _ _ previous =>
      simp only [
        whole,
        arrival,
        Game.value,
        previous,
        sum_mul_add_dotProduct
      ]
    | stop state =>
      simp [whole, arrival, Game.value]

end Trunk
