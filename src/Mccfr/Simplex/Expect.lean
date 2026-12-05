import Mccfr.Simplex
namespace Simplex

variable
  {V : Type*}
  [AddCommGroup V]
  [Module ℝ V]

/-- The probability-weighted average of the values. -/
noncomputable def
  expect
    (lottery : Simplex V)
  :
    V
  :=
    Finsupp.linearCombination ℝ id lottery.weights

theorem
  expect_eq_sum
    (lottery : Simplex V)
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
    (lottery : Simplex V)
    (shift   : V)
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
    simp only [Finsupp.sum]
    rw [
      ← Finset.sum_smul,
        total,
        one_smul
    ]

end Simplex
