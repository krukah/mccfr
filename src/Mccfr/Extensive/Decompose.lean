import Mccfr.Extensive.Flow
import Mccfr.Extensive.Credit
import Mccfr.Extensive.Gain
import Mccfr.Form.Cfactual.Decompose
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [Fintype I]
  [DecidableEq I]

/-- Regret decomposition: the exact flow credits a player exactly its gain from deviating. -/
theorem
  credit_flow
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (player     : P)
    (strategy   : Strategy I)
  :
    extensive.credit comparator player strategy (extensive.flow strategy) =
    extensive.gain   comparator player strategy
  :=
    by
    have root := extensive.game.decomposes comparator strategy player extensive.past (fun _ => []) 1 extensive.recalled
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
        extensive.game.silent strategy info player mine 1,
        dotProduct_zero,
        mul_zero
      ]

end Extensive
