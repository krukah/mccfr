import Mccfr
import GameTheory.Math.Probability.ExpectationAtoms
namespace Bridge

variable
  {V : Type*}

/-- A simplex as Mathlib's probability mass function: the same weights, read in `ℝ≥0∞`. -/
noncomputable def
  pmf
    (simplex : Simplex V)
  :
    PMF V
  :=
    PMF.ofFinset
      (fun v => ENNReal.ofReal (simplex.weights v))
      simplex.weights.support
      (by
        rw [
          ← ENNReal.ofReal_sum_of_nonneg fun v _ => simplex.weights_nonneg v,
          ← ENNReal.ofReal_one
        ]
        exact congrArg ENNReal.ofReal (Convexity.StdSimplex.total simplex))
      (fun v absent => by
        simp [Finsupp.notMem_support_iff.mp absent])

theorem
  toReal_pmf
    (simplex : Simplex V)
    (v       : V)
  :
    (pmf simplex v).toReal = simplex.weights v
  :=
    by
    rw [
      pmf,
      PMF.ofFinset_apply,
      ENNReal.toReal_ofReal (simplex.weights_nonneg v)
    ]

theorem
  mem_support_pmf
    (simplex : Simplex V)
    (v       : V)
  :
    v ∈ (pmf simplex).support ↔ simplex.weights v ≠ 0
  :=
    by
    rw [
      pmf,
      PMF.mem_support_ofFinset_iff
    ]
    simp [(simplex.weights_nonneg v).lt_iff_ne']

/-- Their expectation under the simplex's law is our mean. -/
theorem
  expect_pmf
    (simplex : Simplex V)
    (measure : V → ℝ)
  :
    GameTheory.Math.Probability.expect (pmf simplex) measure = simplex.mean measure
  :=
    by
    rw [
      GameTheory.Math.Probability.expect,
      Simplex.mean_eq_sum,
      Finsupp.sum,
      tsum_eq_sum fun v absent => by
        rw [
          toReal_pmf,
          Finsupp.notMem_support_iff.mp absent,
          zero_mul
        ]
    ]
    exact Finset.sum_congr rfl fun v _ => by
      rw [
        toReal_pmf,
        smul_eq_mul
      ]

/-- Over finitely many values, the expectation is the density-weighted sum. -/
theorem
  expect_pmf_eq_sum
    [Fintype V]
    (simplex : Simplex V)
    (measure : V → ℝ)
  :
    GameTheory.Math.Probability.expect (pmf simplex) measure = ∑ v, simplex.density v * measure v
  :=
    by
    rw [GameTheory.Math.Probability.expect_eq_sum]
    exact Finset.sum_congr rfl fun v _ => by
      rw [
        toReal_pmf,
        Simplex.density
      ]

end Bridge
