import Mccfr.Simplex.Outcome.Law
namespace Simplex

variable
  {V : Type*}

/-- Hoeffding's lemma: a centered measure within `range` of zero has the moment generating function of a Gaussian
of that deviation, at most. Mathlib's, on the lottery's law. -/
theorem
  mean_exp_le
    (lottery  : Simplex V)
    {measure  : V → ℝ}
    {range    : ℝ}
    (centered : lottery.mean measure = 0)
    (bounded  : ∀ v ∈ lottery.support, |measure v| ≤ range)
    (scale    : ℝ)
  :
    lottery.mean (fun v => Real.exp (scale * measure v)) ≤ Real.exp ((scale * range) ^ 2 / 2)
  :=
    by
    have hoeffding := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := lottery.law)
      (X := fun draw => measure draw.value) (a := -range) (b := range) Measurable.of_discrete.aemeasurable
      (Filter.Eventually.of_forall fun draw => abs_le.mp (bounded _ draw.mem_support))
      ((lottery.integral_law measure).trans centered)
    have mean      :
        MeasureTheory.integral lottery.law (fun draw => Real.exp (scale * measure draw.value))
          = lottery.mean (fun v => Real.exp (scale * measure v)) :=
      lottery.integral_law fun v => Real.exp (scale * measure v)
    have gaussian  := hoeffding.mgf_le scale
    simp only [ProbabilityTheory.mgf] at gaussian
    rw [mean] at gaussian
    refine gaussian.trans_eq (congrArg Real.exp ?_)
    simp [
      sub_neg_eq_add,
      ← two_mul
    ]
    ring

end Simplex
