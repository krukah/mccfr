import Mccfr.Extensive.Myturn
import Mccfr.Strategy.Advantage
import Mccfr.Regret.CumRegret
import Mccfr.Extensive.Flow
import Mccfr.Extensive.Gain
import Mccfr.Game.Counterfactual.Decompose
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

/-- Regret decomposition: the exact flow credits a player exactly its gain from deviating. -/
theorem
  credit_flow
    [DecidableEq I]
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
        gain,
      ← root
    ]
    simp only [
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
