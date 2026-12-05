import Mccfr.Simplex.Expect
namespace Simplex

variable
  {V : Type*}

/-- No randomness: always `value`. -/
noncomputable def
  pure
    (value : V)
  :
    Simplex V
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

end Simplex
