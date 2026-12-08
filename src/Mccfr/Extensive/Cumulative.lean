import Mccfr.Extensive.Decompose
import Mccfr.Extensive.Gain
import Mccfr.Regret.CumRegret
import Mccfr.Strategy.DotProduct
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
    simpa using extensive.sum_mul_gain_eq_sum_cumRegret comparator player strategies (fun _ => 1) epochs

/-- If every edge's weighted regret stays below its infoset's `limit`, no fixed deviation's weighted gain exceeds its
infosets' limits: whatever bounds regret at one decision bounds it on the tree. -/
theorem
  sum_mul_gain_le_of_forall_cumRegret_le
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (player     : P)
    (strategies : ℕ → Strategy I)
    (weights    : ℕ → ℝ)
    (epochs     : ℕ)
    {limit      : I → ℝ}
    (semipos    : ∀ info, 0 ≤ limit info)
    (limited    : ∀ info a,
      Regret.cumRegret
        (fun t => strategies t info)
        (fun t => weights t • extensive.flow (strategies t) info)
        epochs a ≤
      limit info)
  :
    ∑ t ∈ Finset.range epochs, weights t * extensive.gain comparator player (strategies t) ≤
    ∑ info ∈ myturn player, limit info
  :=
    by
    rw [sum_mul_gain_eq_sum_cumRegret]
    exact Finset.sum_le_sum fun info _ =>
      comparator.reach_mul_dotProduct_le_of_forall_le (extensive.past info) info (semipos info) (limited info)

end Extensive
