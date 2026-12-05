import Mccfr.Extensive.Flow
import Mccfr.Extensive.Myturn
import Mccfr.Form.Cfactual.Decompose
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]
  [Fintype I]
  [DecidableEq I]

/-- Regret decomposition: a seat's value gain is its comparator's reach-weighted advantage on the flow. -/
theorem
  value_splice_sub
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (seat       : Fin 2)
  :
    extensive.game.value (comparator.splice strategy seat) seat - extensive.game.value strategy seat =
    ∑ info ∈ myturn seat,
    comparator.reach (extensive.past info) * ((comparator info).density - (strategy info).density) ⬝ᵥ
    extensive.flow strategy info
  :=
    by
    have root := extensive.game.decomposes comparator strategy seat extensive.past (fun _ => []) 1 extensive.recalled
    rw [
      Strategy.reach_nil,
      one_mul,
      one_mul
    ] at root
    rw [
      ← root,
        Strategy.advantage,
        myturn,
        Finset.sum_filter
    ]
    refine Finset.sum_congr rfl fun info _ => ?_
    split_ifs with mine
    · rw [
        flow,
        mine
      ]
    · rw [
        extensive.game.cfactual_eq_zero_of_ne strategy seat info mine 1,
        dotProduct_zero,
        mul_zero
      ]

end Extensive
