import Mccfr.Extensive.Flow
import Mccfr.State.Spec.CfrGame.Decompose
namespace Extensive

variable
  {Info : Type*}
  {Edge : Type*}
  [CfrEdge Edge]
  [CfrInfo Info Edge]
  [Fintype Info]
  [DecidableEq Info]

/-- A seat's infosets. -/
def
  owned
    (seat : Fin 2)
  :
    Finset Info
  :=
    Finset.univ.filter fun info => CfrInfo.seat info = seat

/-- Regret decomposition: a seat's value gain is its comparator's reach-weighted advantage on the flow. -/
theorem
  value_splice_sub
    (extensive    : Extensive Info)
    (comparator : Strategy Info)
    (strategy   : Strategy Info)
    (seat       : Fin 2)
  :
    extensive.game.value (comparator.splice strategy seat) seat - extensive.game.value strategy seat =
    ∑ info ∈ owned seat,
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
        owned,
        Finset.sum_filter
    ]
    refine Finset.sum_congr rfl fun info _ => ?_
    split_ifs with mine
    · rw [flow, mine]
    · rw [extensive.game.cfactual_of_ne strategy seat info mine 1, dotProduct_zero, mul_zero]

end Extensive
