import Mccfr.Extensive.CounterfactualTable
import Mccfr.Extensive.DeviationGain
import Mccfr.Game.Counterfactual.Decompose
import Mccfr.Strategy.DotProduct
import Mccfr.Extensive.Blackwell
namespace Extensive

variable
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
    comparator.advantage strategy extensive.past (infosetsOf player)

/-- Summed credit for any tables is each infoset's cumulative regret on them, seen through the comparator. -/
theorem
  sum_credit_eq_sum_cumulativeRegret
    (strategies : ℕ → Strategy I)
    (tables     : ℕ → Table I)
    (epochs     : ℕ)
  :
    ∑ t ∈ Finset.range epochs, extensive.credit comparator player (strategies t) (tables t) =
    ∑ info ∈ infosetsOf player,
    comparator.reach (extensive.past info) *
    (comparator info).density ⬝ᵥ
    Regret.cumulativeRegret (fun t => strategies t info) (fun t => tables t info) epochs
  :=
    by
    simp only [
      Regret.cumulativeRegret,
      dotProduct_sum,
      Finset.mul_sum,
      Regret.density_dotProduct_instantaneousRegret
    ]
    exact Finset.sum_comm

variable
  (strategies : ℕ → Strategy I)
  (weights : ℕ → ℝ)
  (epochs : ℕ)

/-- Regret decomposition: the exact counterfactual table credits a player exactly its gain from deviating. -/
theorem
  credit_counterfactualTable
    (strategy : Strategy I)
  :
    extensive.credit        comparator player strategy (extensive.counterfactualTable strategy) =
    extensive.deviationGain comparator player strategy
  :=
    by
    have root := extensive.game.decomposes comparator strategy player extensive.past (fun _ => []) 1 extensive.recalled
    rw [
      Strategy.reach_nil,
      one_mul,
      one_mul
    ] at root
    rw [
        deviationGain,
      ← root
    ]
    simp only [
      Strategy.advantage_apply,
      infosetsOf,
      Finset.sum_filter
    ]
    refine Finset.sum_congr rfl fun info _ => ?_
    split_ifs with mine
    · rw [
        counterfactualTable,
        mine
      ]
    · rw [
        extensive.game.silent strategy info player mine 1,
        dotProduct_zero,
        mul_zero
      ]

/-- A deviation's weighted gain is each infoset's cumulative regret on the weighted counterfactual tables. -/
theorem
  sum_mul_deviationGain_eq_sum_cumulativeRegret
  :
    ∑ t ∈ Finset.range epochs, weights t * extensive.deviationGain comparator player (strategies t) =
    ∑ info ∈ infosetsOf player,
    comparator.reach (extensive.past info) *
    (comparator info).density ⬝ᵥ
    Regret.cumulativeRegret (fun t => strategies t info)
      (fun t => weights t • extensive.counterfactualTable (strategies t) info) epochs
  :=
    by
    simp only [
      ← credit_counterfactualTable,
      ← smul_eq_mul,
      ← map_smul
    ]
    exact extensive.sum_credit_eq_sum_cumulativeRegret comparator player strategies
      (fun t => weights t • extensive.counterfactualTable (strategies t)) epochs

/-- A deviation's summed gain is each infoset's cumulative regret, seen through the comparator. -/
theorem
  sum_deviationGain_eq_sum_cumulativeRegret
  :
    ∑ t ∈ Finset.range epochs, extensive.deviationGain comparator player (strategies t) =
    ∑ info ∈ infosetsOf player,
    comparator.reach (extensive.past info) *
    (comparator info).density ⬝ᵥ
    Regret.cumulativeRegret (fun t => strategies t info) (fun t => extensive.counterfactualTable (strategies t) info)
      epochs
  :=
    by
    simpa using extensive.sum_mul_deviationGain_eq_sum_cumulativeRegret comparator player strategies (fun _ => 1) epochs

/-- If every edge's weighted regret stays below its infoset's `limit`, no fixed deviation's weighted gain exceeds its
infosets' limits: whatever bounds regret at one decision bounds it on the tree. -/
theorem
  sum_mul_deviationGain_le_of_forall_cumulativeRegret_le
    {limit   : I → ℝ}
    (semipos : ∀ info, 0 ≤ limit info)
    (limited : ∀ info a,
      Regret.cumulativeRegret
        (fun t => strategies t info)
        (fun t => weights t • extensive.counterfactualTable (strategies t) info)
        epochs a ≤
      limit info)
  :
    ∑ t ∈ Finset.range epochs, weights t * extensive.deviationGain comparator player (strategies t) ≤
    ∑ info ∈ infosetsOf player, limit info
  :=
    by
    rw [sum_mul_deviationGain_eq_sum_cumulativeRegret]
    exact Finset.sum_le_sum fun info _ =>
      comparator.reach_mul_dotProduct_le_of_forall_le (extensive.past info) info (semipos info) (limited info)

/-- If every edge's weighted regret stays below `scale` times its infoset's Blackwell bound, no fixed deviation's
weighted gain exceeds `scale` times the player's: the last step of every regret headline. -/
theorem
  sum_mul_deviationGain_le_mul_blackwell
    {bound   : ℝ}
    (bounded : extensive.game.Bounded bound)
    {scale   : ℝ}
    (semipos : 0 ≤ scale)
    (horizon : ℕ)
    (below   : ∀ info a,
      Regret.cumulativeRegret
        (fun t => strategies t info)
        (fun t => weights t • extensive.counterfactualTable (strategies t) info)
        epochs a ≤
      scale * Regret.blackwell (Menu info) (2 * bound) horizon)
  :
    ∑ t ∈ Finset.range epochs, weights t * extensive.deviationGain comparator player (strategies t) ≤
    scale * blackwell I bound horizon player
  :=
    by
    have doubled : 0 ≤ 2 * bound := by linarith [extensive.game.bound_nonneg player bounded]
    rw [
      blackwell,
      Finset.mul_sum
    ]
    exact extensive.sum_mul_deviationGain_le_of_forall_cumulativeRegret_le comparator player strategies weights epochs
      (fun info => mul_nonneg semipos (Regret.blackwell_nonneg (E := Menu info) doubled horizon)) below

end Extensive
