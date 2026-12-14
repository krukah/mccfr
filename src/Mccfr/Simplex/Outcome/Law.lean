import Mccfr.Simplex.Outcome
import Mccfr.Simplex.Prob
namespace Simplex

variable
  {V : Type*}
  (lottery : Simplex V)

/-- The lottery as Mathlib's probability mass function on its draws, read as a measure. -/
noncomputable def
  law
  :
    MeasureTheory.Measure lottery.Outcome
  :=
    (PMF.ofFintype (fun draw => ENNReal.ofReal (lottery.weights draw.value)) (by
      rw [
        ← ENNReal.ofReal_sum_of_nonneg fun draw _ => lottery.weights_nonneg _,
          sum_outcome,
        ← ENNReal.ofReal_one
      ]
      exact congrArg ENNReal.ofReal (Convexity.StdSimplex.total lottery))).toMeasure

instance
  :
    MeasureTheory.IsProbabilityMeasure lottery.law
  :=
    PMF.toMeasure.isProbabilityMeasure _

theorem
  measureReal_law_singleton
    (draw : lottery.Outcome)
  :
    lottery.law.real (Singleton.singleton draw) = lottery.weights draw.value
  :=
    by
    rw [
      law,
      MeasureTheory.measureReal_def,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete),
      PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (lottery.weights_nonneg _)
    ]

/-- Integrating a measure of the draw against the law is the lottery's mean. -/
theorem
  integral_law
    (measure : V → ℝ)
  :
    MeasureTheory.integral lottery.law (fun draw => measure draw.value) = lottery.mean measure
  :=
    by
    rw [
      MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite,
      mean_eq_sum,
      Finsupp.sum
    ]
    simp only [measureReal_law_singleton]
    exact lottery.sum_outcome fun v => lottery.weights v • measure v

/-- The law of the draws satisfying `event` is the lottery's probability of it. -/
theorem
  measureReal_law
    (event : V → Prop)
  :
    lottery.law.real (Set.ofPred fun draw => event draw.value) = lottery.prob event
  :=
    by
    rw [
      ← MeasureTheory.integral_indicator_one MeasurableSet.of_discrete,
        prob,
      ← integral_law
    ]
    rfl

end Simplex
