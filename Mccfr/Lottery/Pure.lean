import Mccfr.Lottery.Expect
namespace Lottery

variable
  {V : Type*}

/-- No randomness: always `value`. -/
noncomputable def
  pure
    (value : V)
  :
    Lottery V
  :=
    Convexity.StdSimplex.single value

theorem
  expect_pure
    [AddCommGroup V]
    [Module ℝ V]
    (value : V)
  :
    (pure value).expect = value
  :=
    by
    simp [
      expect,
      pure
    ]

end Lottery
