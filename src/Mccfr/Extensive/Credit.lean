import Mccfr.Extensive.Myturn
import Mccfr.Strategy.Advantage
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

/-- What a table of counterfactual values credits `player` for deviating from `strategy` to `comparator`: the
comparator's advantage at the player's infosets. -/
noncomputable abbrev
  credit
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (player     : P)
    (strategy   : Strategy I)
  :
    Table I →ₗ[ℝ] ℝ
  :=
    comparator.advantage strategy extensive.past (myturn player)

/-- Summed credit for any tables is each infoset's cumulative regret on them, seen through the comparator. -/
theorem
  sum_credit_eq_sum_cumRegret
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (player     : P)
    (strategies : ℕ → Strategy I)
    (flows      : ℕ → Table I)
    (epochs     : ℕ)
  :
    ∑ t ∈ Finset.range epochs, extensive.credit comparator player (strategies t) (flows t) =
    ∑ info ∈ myturn player,
    comparator.reach (extensive.past info) *
    (comparator info).density ⬝ᵥ
    Regret.cumRegret (fun t => strategies t info) (fun t => flows t info) epochs
  :=
    by
    simp only [
      Strategy.advantage_apply,
      Regret.cumRegret,
      dotProduct_sum,
      Finset.mul_sum,
      Regret.density_dotProduct_gain
    ]
    exact Finset.sum_comm

end Extensive
