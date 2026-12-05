import Mccfr.Extensive.Decompose
import Mccfr.Extensive.Gain
import Mccfr.Regret.CumRegret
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

/-- A deviation's summed gain is each infoset's cumulative regret, seen through the comparator. -/
theorem
  sum_gain_eq_sum_cumRegret
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (player     : P)
    (strategies : ℕ → Strategy I)
    (epochs     : ℕ)
  :
    ∑ t ∈ Finset.range epochs, extensive.gain comparator player (strategies t) =
    ∑ info ∈ myturn player,
    comparator.reach (extensive.past info) *
    (comparator info).density ⬝ᵥ
    Regret.cumRegret (fun t => strategies t info) (fun t => extensive.flow (strategies t) info) epochs
  :=
    by
    simp only [
      ← credit_flow,
        Strategy.advantage_apply,
        Regret.cumRegret,
        dotProduct_sum,
        Finset.mul_sum,
        Regret.density_dotProduct_gain
    ]
    exact Finset.sum_comm

end Extensive
