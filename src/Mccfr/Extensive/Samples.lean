import Mccfr.Extensive.Flow
import Mccfr.Game.Sample.Sampled
import Mccfr.Sampler
import Mccfr.Simplex.Support
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

variable
  [DecidableEq I]

/-- `sampler` estimates the flow: on average its draw is the exact flow, and every draw stays within `bound`. -/
structure
  Samples
    (extensive : Extensive I)
    (bound     : ℝ)
    (sampler   : Sampler I)
  :
    Prop
  where
    mean_eq_flow : ∀ strategy, (sampler strategy).mean id = extensive.flow strategy
    abs_le       : ∀ strategy, ∀ flow ∈ (sampler strategy).support, ∀ info edge, |flow info edge| ≤ bound

/-- Every sampled flow's values at an infoset lie within twice the bound of each other. -/
theorem
  diam_range_le_of_samples
    {extensive : Extensive I}
    {bound     : ℝ}
    {sampler   : Sampler I}
    (samples   : extensive.Samples bound sampler)
    (strategy  : Strategy I)
    {flow      : Table I}
    (drawn     : flow ∈ (sampler strategy).support)
    (info      : I)
  :
    Metric.diam (Set.range (flow info)) ≤ 2 * bound
  :=
    Weights.diam_range_le_of_forall_abs_le
      (flow info)
      (samples.abs_le strategy flow drawn info)

/-- One unbiased walk per player, each `Sampled` within `bound`, their counterfactual values combined, estimates
the flow: the shape of every sampler built on `Game.walk`. -/
theorem
  samples_total
    (extensive : Extensive I)
    {bound     : ℝ}
    (walks     : Strategy I → P → Simplex (Draw I))
    (unbiased  : ∀ strategy player, (walks strategy player).mean id =
      (extensive.game.counterfactual strategy player 1, extensive.game.value strategy player))
    (sampled   : ∀ strategy player, ∀ draw ∈ (walks strategy player).support,
      Game.Sampled player extensive.past [] bound draw)
  :
    extensive.Samples bound fun strategy => Simplex.total fun player => (walks strategy player).map Prod.fst
  where
    mean_eq_flow strategy := by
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
    abs_le strategy flow drawn info edge := by
      obtain ⟨tables, each, summed⟩ := Simplex.exists_of_mem_support_total _ drawn
      choose draws inner projected using fun player => Simplex.exists_of_mem_support_map (each player)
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
