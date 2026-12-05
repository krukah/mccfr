import Mccfr.Lottery.Expect
namespace Lottery

variable
  {Value : Type*}
  {Other : Type*}

/-- The same draw, its value transformed by `function`. -/
noncomputable def
  map
    (function : Value → Other)
    (lottery  : Lottery Value)
  :
    Lottery Other
  :=
    Convexity.StdSimplex.map function lottery

/-- Expectation commutes with a linear map. -/
theorem
  expect_map_of_isLinearMap
    [AddCommGroup Value]
    [Module ℝ Value]
    [AddCommGroup Other]
    [Module ℝ Other]
    {function : Value → Other}
    (linear   : IsLinearMap ℝ function)
    (lottery  : Lottery Value)
  :
    (lottery.map function).expect = function lottery.expect
  :=
    by
    rw [
      expect,
      map,
      Convexity.StdSimplex.weights_map,
      Finsupp.linearCombination_mapDomain,
      expect
    ]
    exact (LinearMap.map_finsupp_linearCombination (linear.mk' function) _).symm

/-- Shifting every value shifts the expectation. -/
theorem
  expect_map_const_add
    [AddCommGroup Value]
    [Module ℝ Value]
    (shift   : Value)
    (lottery : Lottery Value)
  :
    (lottery.map (shift + ·)).expect = shift + lottery.expect
  :=
    by
    rw [
      expect,
      map,
      Convexity.StdSimplex.weights_map,
      Finsupp.linearCombination_mapDomain,
      Finsupp.linearCombination_apply,
      add_comm
    ]
    simpa [add_comm] using lottery.weights_sum_smul_add shift

end Lottery
