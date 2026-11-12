import Mccfr.Normal.Nash
import Mccfr.Regret.CumRegret

namespace Normal

open Regret

variable {Hero Villain : Type*} [CfrEdge Hero] [CfrEdge Villain]

/-- Against the villain's average, no hero policy beats the hero's average value by more than its regret. -/
theorem
  expectedValue_averagedStrategy_le
    (payoff : Hero → Villain → ℝ)
    (heroes : ℕ → Policy Hero)
    (villains : ℕ → Policy Villain)
    {epochs : ℕ}
    (positive : 0 < epochs)
    {bound : ℝ}
    (regret : ∀ e, cumRegret heroes (fun t => cfactual payoff (villains t)) epochs e ≤ bound)
    (hero : Policy Hero)
  :
    expectedValue payoff hero (Policy.averagedStrategy villains epochs positive)
      ≤ (∑ t ∈ Finset.range epochs, expectedValue payoff (heroes t) (villains t) + bound) / epochs
  :=
    by
    set value := ∑ t ∈ Finset.range epochs, expectedValue payoff (heroes t) (villains t)
    have each : ∀ e, ∑ t ∈ Finset.range epochs, cfactual payoff (villains t) e ≤ value + bound := by
      intro edge
      have total := regret edge
      simp only [
        cumRegret,
        gain,
        Finset.sum_apply,
        Finset.sum_sub_distrib] at total
      simp only [
        value,
        expectedValue]
      linarith
    calc expectedValue payoff hero (Policy.averagedStrategy villains epochs positive)
      _ = (epochs : ℝ)⁻¹ * ∑ e, hero e * ∑ t ∈ Finset.range epochs, cfactual payoff (villains t) e := by
        rw [
          expectedValue,
          cfactual_averagedStrategy,
          dotProduct_smul,
          smul_eq_mul]
        simp only [
          dotProduct,
          Finset.sum_apply]
      _ ≤ (epochs : ℝ)⁻¹ * ∑ e, hero e * (value + bound) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        apply Finset.sum_le_sum
        intro edge _
        exact mul_le_mul_of_nonneg_left (each edge) (hero.nonneg edge)
      _ = (value + bound) / epochs := by
        rw [
          ← Finset.sum_mul,
          hero.normalized]
        ring

/-- Folk theorem: when both seats have small regret, their averages form an approximate Nash equilibrium. -/
theorem
  nash_averagedStrategy
    (payoff : Hero → Villain → ℝ)
    (heroes : ℕ → Policy Hero)
    (villains : ℕ → Policy Villain)
    {epochs : ℕ}
    (positive : 0 < epochs)
    {heroBound villainBound : ℝ}
    (heroRegret : ∀ e, cumRegret heroes (fun t => cfactual payoff (villains t)) epochs e ≤ heroBound)
    (villainRegret : ∀ e, cumRegret villains (fun t => cfactual (flip payoff) (heroes t)) epochs e ≤ villainBound)
  :
    Nash payoff
      ((heroBound + villainBound) / epochs)
      (Policy.averagedStrategy heroes epochs positive)
      (Policy.averagedStrategy villains epochs positive)
  :=
    by
    intro hero villain
    have heroBest := expectedValue_averagedStrategy_le payoff heroes villains positive heroRegret hero
    have villainBest := expectedValue_averagedStrategy_le (flip payoff) villains heroes positive villainRegret villain
    simp only [
      expectedValue_flip,
      Finset.sum_neg_distrib] at villainBest
    have split : (heroBound + villainBound) / epochs
        = (∑ t ∈ Finset.range epochs, expectedValue payoff (heroes t) (villains t) + heroBound) / epochs
          + (-∑ t ∈ Finset.range epochs, expectedValue payoff (heroes t) (villains t) + villainBound) / epochs := by
      ring
    rw [split]
    linarith

end Normal
