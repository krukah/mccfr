import Mccfr.Simplex.Expect
namespace Simplex

variable
  {V     : Type*}
  {Other : Type*}

/-- The same draw, its value transformed by `function`. -/
noncomputable def
  map
    (function : V → Other)
    (lottery  : Simplex V)
  :
    Simplex Other
  :=
    Convexity.StdSimplex.map function lottery

/-- Expectation commutes with a linear map. -/
theorem
  expect_map_of_isLinearMap
    [AddCommGroup V]
    [Module ℝ V]
    [AddCommGroup Other]
    [Module ℝ Other]
    {function : V → Other}
    (linear   : IsLinearMap ℝ function)
    (lottery  : Simplex V)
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
    [AddCommGroup V]
    [Module ℝ V]
    (shift   : V)
    (lottery : Simplex V)
  :
    (lottery.map fun v => shift + v).expect = shift + lottery.expect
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

end Simplex
