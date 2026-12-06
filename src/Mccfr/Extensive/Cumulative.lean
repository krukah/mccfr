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
    simp only [← credit_flow]
    exact extensive.sum_credit_eq_sum_cumRegret comparator player strategies
      (fun t => extensive.flow (strategies t)) epochs

/-- A deviation's weighted gain is each infoset's cumulative regret on the weighted flows. -/
theorem
  sum_mul_gain_eq_sum_cumRegret
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (player     : P)
    (strategies : ℕ → Strategy I)
    (weights    : ℕ → ℝ)
    (epochs     : ℕ)
  :
    ∑ t ∈ Finset.range epochs, weights t * extensive.gain comparator player (strategies t) =
    ∑ info ∈ myturn player,
    comparator.reach (extensive.past info) *
    (comparator info).density ⬝ᵥ
    Regret.cumRegret (fun t => strategies t info) (fun t => weights t • extensive.flow (strategies t) info) epochs
  :=
    by
    simp only [
      ← credit_flow,
      ← smul_eq_mul,
      ← map_smul
    ]
    exact extensive.sum_credit_eq_sum_cumRegret comparator player strategies
      (fun t => weights t • extensive.flow (strategies t)) epochs

end Extensive
