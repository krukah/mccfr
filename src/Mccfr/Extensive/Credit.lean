import Mccfr.Extensive.Myturn
import Mccfr.Regret.CumRegret
import Mccfr.Extensive.Flow
import Mccfr.Extensive.Gain
import Mccfr.Game.Counterfactual.Decompose
import Mccfr.Game.Counterfactual.Bounded
import Mccfr.Strategy.DotProduct
import Mccfr.Extensive.Blackwell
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
  (extensive : Extensive I)
  (comparator : Strategy I)
  (player : P)

/-- What a table of counterfactual values credits `player` for deviating from `strategy` to `comparator`: the
comparator's advantage at the player's infosets. -/
noncomputable abbrev
  credit
    (strategy : Strategy I)
  :
    Table I →ₗ[ℝ] ℝ
  :=
    comparator.advantage strategy extensive.past (myturn player)

/-- Summed credit for any tables is each infoset's cumulative regret on them, seen through the comparator. -/
theorem
  sum_credit_eq_sum_cumRegret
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

variable
  [DecidableEq I]
  (strategies : ℕ → Strategy I)
  (weights : ℕ → ℝ)
  (epochs : ℕ)

/-- Regret decomposition: the exact flow credits a player exactly its gain from deviating. -/
theorem
  credit_flow
    (strategy : Strategy I)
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

/-- A deviation's weighted gain is each infoset's cumulative regret on the weighted flows. -/
theorem
  sum_mul_gain_eq_sum_cumRegret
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
    {limit   : I → ℝ}
    (semipos : ∀ info, 0 ≤ limit info)
    (limited : ∀ info a,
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

/-- If every edge's weighted regret stays below `scale` times its infoset's Blackwell bound, no fixed deviation's
weighted gain exceeds `scale` times the player's: the last step of every regret headline. -/
theorem
  sum_mul_gain_le_mul_blackwell
    {bound   : ℝ}
    (bounded : extensive.game.Bounded bound)
    {scale   : ℝ}
    (semipos : 0 ≤ scale)
    (horizon : ℕ)
    (below   : ∀ info a,
      Regret.cumRegret
        (fun t => strategies t info)
        (fun t => weights t • extensive.flow (strategies t) info)
        epochs a ≤
      scale * Regret.blackwell (Menu info) (2 * bound) horizon)
  :
    ∑ t ∈ Finset.range epochs, weights t * extensive.gain comparator player (strategies t) ≤
    scale * blackwell I bound horizon player
  :=
    by
    have doubled : 0 ≤ 2 * bound := by linarith [extensive.game.bound_nonneg player bounded]
    rw [
      blackwell,
      Finset.mul_sum
    ]
    exact extensive.sum_mul_gain_le_of_forall_cumRegret_le comparator player strategies weights epochs
      (fun info => mul_nonneg semipos (Regret.blackwell_nonneg (E := Menu info) doubled horizon)) below

end Extensive
