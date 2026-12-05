import Mccfr.Extensive.Flow
import Mccfr.Extensive.Credit
import Mccfr.Extensive.Gain
import Mccfr.Form.Cfactual.Decompose
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]
  [Fintype I]
  [DecidableEq I]

/-- Regret decomposition: the exact flow credits a seat exactly its gain from deviating. -/
theorem
  credit_flow
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (seat       : Fin 2)
    (strategy   : Strategy I)
  :
    extensive.credit comparator seat strategy (extensive.flow strategy) =
    extensive.gain   comparator seat strategy
  :=
    by
    have root := extensive.game.decomposes comparator strategy seat extensive.past (fun _ => []) 1 extensive.recalled
    rw [
      Strategy.reach_nil,
      one_mul,
      one_mul
    ] at root
    rw [
        credit_apply,
        gain,
      ← root,
        Strategy.advantage_apply,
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
