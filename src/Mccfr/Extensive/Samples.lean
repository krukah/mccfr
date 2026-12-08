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

/-- One walk per player, each `Sampled` within `bound`, combines to a flow within `bound`: only an infoset's own
player's walk reaches it. -/
theorem
  abs_total_fst_le
    (extensive : Extensive I)
    {bound     : ℝ}
    (walks     : P → Simplex (Draw I))
    (sampled   : ∀ player, ∀ draw ∈ (walks player).support, Game.Sampled player extensive.past [] bound draw)
    {flow      : Table I}
    (drawn     : flow ∈ (Simplex.total fun player => (walks player).map Prod.fst).support)
    (info      : I)
    (edge      : Menu info)
  :
    |flow info edge| ≤ bound
  :=
    by
    obtain ⟨tables, each, summed⟩ := Simplex.exists_of_mem_support_total _ drawn
    choose draws inner projected using fun player => Simplex.exists_of_mem_support_map (each player)
    have quiet : ∀ player, player ≠ Info.player info → tables player info edge = 0 := fun player moved => by
      rw [
        ← projected player,
          (sampled player (draws player) (inner player)).other_eq_zero info (Ne.symm moved)
      ]
      rfl
    rw [
      ← summed,
        Finset.sum_apply,
        Finset.sum_apply,
        Fintype.sum_eq_single (Info.player info) quiet,
      ← projected
    ]
    exact (sampled _ _ (inner _)).abs_entry_le info edge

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

/-- One unbiased walk per player, their counterfactual values combined, is the flow on average. -/
theorem
  mean_total_fst
    (extensive : Extensive I)
    (strategy  : Strategy I)
    (walks     : P → Simplex (Draw I))
    (unbiased  : ∀ player, (walks player).mean id =
      (extensive.game.counterfactual strategy player 1, extensive.game.value strategy player))
  :
    (Simplex.total fun player => (walks player).map Prod.fst).mean id = extensive.flow strategy
  :=
    by
    have linear : IsLinearMap ℝ (Prod.fst : Draw I → Table I) :=
      (LinearMap.fst ℝ (Table I) ℝ).isLinear
    simp only [
      Simplex.mean_total,
      Simplex.mean_map,
      id_eq,
      Simplex.mean_of_isLinearMap linear,
      unbiased
    ]
    funext info
    rw [
      Finset.sum_apply,
      Fintype.sum_eq_single (Info.player info) fun player moved =>
        extensive.game.silent strategy info player (Ne.symm moved) 1
    ]
    rfl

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
    mean_eq_flow strategy   := extensive.mean_total_fst strategy _ (unbiased strategy)
    abs_le strategy _ drawn := extensive.abs_total_fst_le _ (sampled strategy) drawn

end Extensive
