import Mccfr.Lottery
namespace Lottery

variable
  {Value : Type*}
  [AddCommGroup Value]
  [Module ℝ Value]

/-- The probability-weighted average of the values. -/
noncomputable def
  expect
    (lottery : Lottery Value)
  :
    Value
  :=
    Finsupp.linearCombination ℝ id lottery.weights

theorem
  expect_eq_sum
    (lottery : Lottery Value)
  :
    lottery.expect = lottery.weights.sum fun v r => r • v
  :=
    by
    rw [
      expect,
      Finsupp.linearCombination_apply
    ]
    rfl

/-- Adding `shift` to every value adds it to the expectation: the weights sum to one. -/
theorem
  weights_sum_smul_add
    (lottery : Lottery Value)
    (shift   : Value)
  :
    (lottery.weights.sum fun v r => r • (v + shift)) = lottery.expect + shift
  :=
    by
    have total := Convexity.StdSimplex.total lottery
    rw [Finsupp.sum] at total
    simp only [
      smul_add,
      Finsupp.sum_add,
      expect_eq_sum
    ]
    congr 1
    unfold Finsupp.sum
    rw [
      ← Finset.sum_smul,
        total,
        one_smul
    ]

end Lottery
