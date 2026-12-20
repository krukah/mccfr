import Mccfr.Extensive.CounterfactualTable
import Mccfr.Game.Confined
import Mccfr.Sampler
namespace Extensive

variable
  [Info I E P]
  (extensive : Extensive I)

/-- `sampler` estimates the counterfactual table: on average its draw is the exact counterfactual table, and every
draw stays within `bound`. -/
structure
  Estimates
    (bound   : ℝ)
    (sampler : Sampler I)
  :
    Prop
  where
    mean_eq_counterfactualTable : ∀ strategy, (sampler strategy).mean id = extensive.counterfactualTable strategy
    abs_le                      :
      ∀ strategy, ∀ table ∈ (sampler strategy).support, ∀ info edge, |table info edge| ≤ bound

/-- Every sampled table's values at an infoset lie within twice the bound of each other. -/
theorem
  diam_range_le_of_estimates
    {extensive : Extensive I}
    {bound     : ℝ}
    {sampler   : Sampler I}
    (estimates : extensive.Estimates bound sampler)
    (strategy  : Strategy I)
    {table     : Table I}
    (drawn     : table ∈ (sampler strategy).support)
    (info      : I)
  :
    Metric.diam (Set.range (table info)) ≤ 2 * bound
  :=
    Weights.diam_range_le_of_forall_abs_le
      (table info)
      (estimates.abs_le strategy table drawn info)

/-- One unbiased walk per player, each `Confined` within `bound`, their counterfactual values combined, estimates
the counterfactual table: the shape of every sampler built on `Game.walk`. -/
theorem
  estimates_total
    {bound    : ℝ}
    (walks    : Strategy I → P → Simplex (Draw I))
    (unbiased : ∀ strategy player, (walks strategy player).mean id =
      (extensive.game.counterfactual strategy player 1, extensive.game.value strategy player))
    (sampled  : ∀ strategy player, ∀ draw ∈ (walks strategy player).support,
      Game.Confined player extensive.past [] bound draw)
  :
    extensive.Estimates bound fun strategy => Simplex.total fun player => (walks strategy player).map Prod.fst
  where
    mean_eq_counterfactualTable strategy := by
      simp only [
        Simplex.mean_total,
        Simplex.mean_map,
        id_eq,
        Simplex.mean_of_isLinearMap (measure := (Prod.fst : Draw I → Table I)) (LinearMap.fst ℝ _ ℝ).isLinear,
        unbiased
      ]
      funext info
      rw [
        Finset.sum_apply,
        Fintype.sum_eq_single (Info.player info) fun player moved =>
          extensive.game.silent strategy info player (Ne.symm moved) 1
      ]
      rfl
    abs_le strategy table drawn info edge := by
      obtain ⟨tables, each, summed⟩ := Simplex.exists_of_mem_support_total _ drawn
      choose draws inner projected using fun player => Simplex.mem_support_map.mp (each player)
      rw [
        ← summed,
          Finset.sum_apply,
          Finset.sum_apply,
          Fintype.sum_eq_single (Info.player info) fun player moved => by
            rw [
              ← projected player,
                (sampled strategy player (draws player) (inner player)).other_eq_zero info (Ne.symm moved)
            ]
            rfl,
        ← projected
      ]
      exact (sampled strategy _ _ (inner _)).abs_entry_le info edge

end Extensive
