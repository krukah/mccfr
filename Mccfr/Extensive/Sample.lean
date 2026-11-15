import Mccfr.Extensive.Flow
import Mccfr.State.Spec.CfrGame.Unbiased
namespace Extensive

universe u v

variable
  {Info : Type u}
  {Edge : Type v}
  [CfrEdge Edge]
  [CfrInfo Info Edge]
  [DecidableEq Info]
  [DecidableEq Edge]

/-- One externally sampled walk per seat, their counterfactual values combined. Rust: `Solver::batch`. -/
noncomputable def
  sample
    (extensive : Extensive Info)
    (strategy  : Strategy Info)
  :
    Lottery.{v} (Table Info)
  :=
    Lottery.total fun seat => (extensive.game.sample strategy seat).map Prod.fst

/-- MCCFR's sampled flow is the vanilla flow on average. -/
theorem
  expect_sample
    (extensive : Extensive Info)
    (strategy  : Strategy Info)
  :
    (extensive.sample strategy).expect = extensive.flow strategy
  :=
    by
    have linear : IsLinearMap ℝ (Prod.fst : Table Info × ℝ → Table Info) :=
      (LinearMap.fst ℝ (Table Info) ℝ).isLinear
    have exact := fun seat => CfrGame.unbiased strategy seat extensive.game
    simp only [CfrGame.Unbiased] at exact
    simp only [
      sample,
      Lottery.expect_total,
      Lottery.expect_map linear,
      exact,
      Fin.sum_univ_two
    ]
    funext info
    have silent := fun seat => extensive.game.cfactual_of_ne strategy seat info
    by_cases first : CfrInfo.seat info = 0
    · rw [Pi.add_apply, flow, first, silent 1 (by rw [first]; decide) 1, add_zero]
    · have second : CfrInfo.seat info = 1 := by omega
      rw [Pi.add_apply, flow, second, silent 0 first 1, zero_add]

end Extensive
