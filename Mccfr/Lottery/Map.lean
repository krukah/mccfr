import Mccfr.Lottery.Expect
namespace Lottery

variable
  {Value : Type*}
  {Other : Type*}

/-- The same draw, its value transformed by `function`. -/
def
  map
    (function : Value → Other)
    (lottery  : Lottery Value)
  :
    Lottery Other
  where
    Space   := lottery.Space
    odds    := lottery.odds
    value s := function (lottery.value s)

/-- Expectation commutes with a linear map. -/
theorem
  expect_map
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
    have commutes := map_sum (linear.mk' function) (fun s => lottery.odds.density s • lottery.value s) Finset.univ
    simp only [IsLinearMap.mk'_apply, map_smul] at commutes
    exact commutes.symm

/-- Shifting every value shifts the expectation. -/
theorem
  expect_map_add
    [AddCommGroup Value]
    [Module ℝ Value]
    (shift   : Value)
    (lottery : Lottery Value)
  :
    (lottery.map (shift + ·)).expect = shift + lottery.expect
  :=
    by
    change ∑ s, lottery.odds.density s • (shift + lottery.value s) = shift + lottery.expect
    simp only [
      expect,
      smul_add,
      Finset.sum_add_distrib,
    ← Finset.sum_smul,
      lottery.odds.unitary,
      one_smul
    ]

end Lottery
