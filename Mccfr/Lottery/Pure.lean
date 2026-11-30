import Mccfr.Lottery.Expect
namespace Lottery

variable
  {Value : Type*}

/-- No randomness: always `value`. -/
noncomputable def
  pure
    (value : Value)
  :
    Lottery Value
  :=
    Convexity.StdSimplex.single value

theorem
  expect_pure
    [AddCommGroup Value]
    [Module ℝ Value]
    (value : Value)
  :
    (pure value).expect = value
  :=
    by
    simp [
      expect,
      pure
    ]

end Lottery
