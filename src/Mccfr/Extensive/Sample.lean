import Mccfr.Extensive.Flow
import Mccfr.Form.Sample.Draws
import Mccfr.Form.Sample.Unbiased
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [DecidableEq I]
  [DecidableEq E]

/-- One externally sampled walk per player, their counterfactual values combined. Rust: `Solver::batch`. -/
noncomputable def
  sample
    (extensive : Extensive I)
    (strategy  : Strategy I)
  :
    Simplex (Table I)
  :=
    Simplex.total fun player => (extensive.game.sample strategy player).map Prod.fst

/-- MCCFR's sampled flow is the vanilla flow on average. -/
theorem
  mean_sample
    (extensive : Extensive I)
    (strategy  : Strategy I)
  :
    (extensive.sample strategy).mean id = extensive.flow strategy
  :=
    by
    have linear : IsLinearMap ℝ (Prod.fst : Table I × ℝ → Table I) :=
      (LinearMap.fst ℝ (Table I) ℝ).isLinear
    have exact  := fun player => Form.unbiased strategy player extensive.game
    simp only [Form.Unbiased] at exact
    simp only [
      sample,
      Simplex.mean_total,
      Simplex.mean_map,
      id_eq,
      Simplex.mean_of_isLinearMap linear,
      exact
    ]
    funext info
    rw [
      Finset.sum_apply,
      Fintype.sum_eq_single (Info.player info) fun player moved =>
        extensive.game.silent strategy info player (Ne.symm moved) 1
    ]
    rfl

/-- Under perfect recall, every sampled flow stays within the payoff bound. -/
theorem
  abs_sample_le
    (extensive : Extensive I)
    (strategy  : Strategy I)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    {flow      : Table I}
    (drawn     : flow ∈ (extensive.sample strategy).support)
    (info      : I)
    (edge      : Menu info)
  :
    |flow info edge| ≤ bound
  :=
    by
    obtain ⟨tables, each, summed⟩ := Simplex.exists_of_mem_support_total _ drawn
    choose draws inner projected using fun player => Simplex.exists_of_mem_support_map (each player)
    have sampled := fun player => Form.draws strategy player extensive.past bound extensive.game (fun _ => [])
      bounded extensive.recalled (draws player) (inner player)
    have quiet : ∀ player, player ≠ Info.player info → tables player info edge = 0 := fun player moved => by
      rw [
        ← projected player,
          (sampled player).other_eq_zero info (Ne.symm moved)
      ]
      rfl
    rw [
      ← summed,
        Finset.sum_apply,
        Finset.sum_apply,
        Fintype.sum_eq_single (Info.player info) quiet,
      ← projected
    ]
    exact (sampled _).abs_entry_le info edge

/-- Every sampled flow's values at an infoset lie within twice the payoff bound of each other. -/
theorem
  diam_range_sample_le
    (extensive : Extensive I)
    (strategy  : Strategy I)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    {flow      : Table I}
    (drawn     : flow ∈ (extensive.sample strategy).support)
    (info      : I)
  :
    Metric.diam (Set.range (flow info)) ≤ 2 * bound
  :=
    Weights.diam_range_le_of_forall_abs_le
      (flow info)
      (extensive.abs_sample_le strategy bounded drawn info)

end Extensive
