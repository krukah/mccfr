import Mccfr.Simplex.DotProduct
import Mccfr.Strategy.Reach
namespace Strategy

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- Seen through a strategy's reach and policy, weights never exceed their total size. -/
theorem
  reach_mul_dotProduct_le
    (strategy : Strategy I)
    (choices  : List (Choice I))
    (info     : I)
    (weights  : Weights (Menu info))
  :
    strategy.reach choices * (strategy info).density ⬝ᵥ weights ≤ ∑ e, |weights e|
  :=
    by
    have semipos : 0 ≤ ∑ e, |weights e| := Finset.sum_nonneg fun e _ => abs_nonneg (weights e)
    have each    := fun a => (le_abs_self (weights a)).trans
      (Finset.single_le_sum (fun e _ => abs_nonneg (weights e)) (Finset.mem_univ a))
    have average := (strategy info).dotProduct_le_of_forall_le each
    have scaled  := mul_le_mul_of_nonneg_left average (strategy.reach_nonneg choices)
    exact scaled.trans (mul_le_of_le_one_left semipos (strategy.reach_le_one choices))

end Strategy
