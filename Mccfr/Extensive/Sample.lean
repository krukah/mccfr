import Mccfr.Extensive.Flow
import Mccfr.State.Spec.Form.Draws
import Mccfr.State.Spec.Form.Unbiased
namespace Extensive

universe u v

variable
  {I : Type u}
  {E : Type v}
  [Fintype E]
  [Info I E]
  [DecidableEq I]
  [DecidableEq E]

/-- One externally sampled walk per seat, their counterfactual values combined. Rust: `Solver::batch`. -/
noncomputable def
  sample
    (extensive : Extensive I)
    (strategy  : Strategy I)
  :
    Lottery (Table I)
  :=
    Lottery.total fun seat => (extensive.game.sample strategy seat).map Prod.fst

/-- MCCFR's sampled flow is the vanilla flow on average. -/
theorem
  expect_sample
    (extensive : Extensive I)
    (strategy  : Strategy I)
  :
    (extensive.sample strategy).expect = extensive.flow strategy
  :=
    by
    have linear : IsLinearMap ℝ (Prod.fst : Table I × ℝ → Table I) :=
      (LinearMap.fst ℝ (Table I) ℝ).isLinear
    have exact  := fun seat => Form.unbiased strategy seat extensive.game
    simp only [Form.Unbiased] at exact
    simp only [
      sample,
      Lottery.expect_total,
      Lottery.expect_map_of_isLinearMap linear,
      exact,
      Fin.sum_univ_two
    ]
    funext info
    have silent := fun seat => extensive.game.cfactual_eq_zero_of_ne strategy seat info
    by_cases first : Info.seat info = 0
    · rw [
        Pi.add_apply,
        flow,
        first,
        silent 1 (by rw [first]; decide) 1,
        add_zero
      ]
    · have second : Info.seat info = 1 := by omega
      rw [
        Pi.add_apply,
        flow,
        second,
        silent 0 first 1,
        zero_add
      ]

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
    obtain ⟨tables, each, summed⟩ := Lottery.exists_of_mem_support_total _ drawn
    choose draws inner projected using fun seat => Lottery.exists_of_mem_support_map (each seat)
    have sampled := fun seat => Form.draws strategy seat extensive.past bound extensive.game (fun _ => [])
      bounded extensive.recalled (draws seat) (inner seat)
    rw [
      summed,
      Fin.sum_univ_two,
      projected 0,
      projected 1,
      Pi.add_apply,
      Pi.add_apply
    ]
    by_cases first : Info.seat info = 0
    · rw [
        (sampled 1).other_eq_zero info (by rw [first]; decide),
        Pi.zero_apply,
        add_zero
      ]
      exact (sampled 0).abs_entry_le info edge
    · have second : Info.seat info = 1 := by omega
      rw [
        (sampled 0).other_eq_zero info (by rw [second]; decide),
        Pi.zero_apply,
        zero_add
      ]
      exact (sampled 1).abs_entry_le info edge

/-- Every sampled flow's values at an infoset lie within twice the payoff bound of each other. -/
theorem
  abs_sample_sub_le
    (extensive : Extensive I)
    (strategy  : Strategy I)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    {flow      : Table I}
    (drawn     : flow ∈ (extensive.sample strategy).support)
    (info      : I)
    (former    : Menu info)
    (latter    : Menu info)
  :
    |flow info former - flow info latter| ≤ 2 * bound
  :=
    by
    have first  := extensive.abs_sample_le strategy bounded drawn info former
    have second := extensive.abs_sample_le strategy bounded drawn info latter
    exact (abs_sub _ _).trans (by linarith)

end Extensive
