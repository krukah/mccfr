import Mccfr.Normal.Nash
import Mccfr.Regret.CumRegret

namespace Normal
open Regret
variable {Hero Vill : Type*} [CfrEdge Hero] [CfrEdge Vill]

/-- Against the vill's average, no hero beats its own average value by more than its regret. -/
theorem
  expectedValue_averagedStrategy_le
    (payoff : Hero → Vill → ℝ)
    (heros : ℕ → Policy Hero)
    (vills : ℕ → Policy Vill)
    {epochs : ℕ}
    (positive : 0 < epochs)
    {bound : ℝ}
    (regret : ∀ e, cumRegret heros (fun t => cfactual payoff (vills t)) epochs e ≤ bound)
    (hero : Policy Hero)
  :
    expectedValue payoff hero (Policy.averagedStrategy vills epochs positive)
      ≤ (∑ t ∈ Finset.range epochs, expectedValue payoff (heros t) (vills t) + bound) / epochs
  :=
    by
    set value := ∑ t ∈ Finset.range epochs, expectedValue payoff (heros t) (vills t)
    have each : ∀ e, ∑ t ∈ Finset.range epochs, cfactual payoff (vills t) e ≤ value + bound := by
      intro edge
      have total := regret edge
      simp only [
        cumRegret,
        gain,
        Finset.sum_apply,
        Finset.sum_sub_distrib
      ] at total
      simp only [
        value,
        expectedValue
      ]
      linarith
    calc expectedValue payoff hero (Policy.averagedStrategy vills epochs positive)
      _ = (epochs : ℝ)⁻¹ * ∑ e, hero.density e * ∑ t ∈ Finset.range epochs, cfactual payoff (vills t) e := by
        rw [
          expectedValue,
          cfactual_averagedStrategy,
          dotProduct_smul,
          smul_eq_mul
        ]
        simp only [
          dotProduct,
          Finset.sum_apply
        ]
      _ ≤ (epochs : ℝ)⁻¹ * ∑ e, hero.density e * (value + bound) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        apply Finset.sum_le_sum
        intro edge _
        exact mul_le_mul_of_nonneg_left (each edge) (hero.semipos edge)
      _ = (value + bound) / epochs := by
        rw [
          ← Finset.sum_mul,
            hero.unitary
        ]
        ring

/-- Folk theorem: low regret for both seats makes their averages a near Nash equilibrium. -/
theorem
  nash_averagedStrategy
    (payoff : Hero → Vill → ℝ)
    (heros : ℕ → Policy Hero)
    (vills : ℕ → Policy Vill)
    {epochs : ℕ}
    (positive : 0 < epochs)
    {heroBound villBound : ℝ}
    (heroRegret : ∀ e, cumRegret heros (fun t => cfactual payoff (vills t)) epochs e ≤ heroBound)
    (villRegret : ∀ e, cumRegret vills (fun t => cfactual (flip payoff) (heros t)) epochs e ≤ villBound)
  :
    Nash payoff
      ((heroBound + villBound) / epochs)
      (Policy.averagedStrategy heros epochs positive)
      (Policy.averagedStrategy vills epochs positive)
  :=
    by
    intro hero vill
    have heroBest := expectedValue_averagedStrategy_le payoff heros vills positive heroRegret hero
    have villBest := expectedValue_averagedStrategy_le (flip payoff) vills heros positive villRegret vill
    simp only [
      expectedValue_flip,
      Finset.sum_neg_distrib
    ] at villBest
    have split : (heroBound + villBound) / epochs
        = (∑ t ∈ Finset.range epochs, expectedValue payoff (heros t) (vills t) + heroBound) / epochs
          + (-∑ t ∈ Finset.range epochs, expectedValue payoff (heros t) (vills t) + villBound) / epochs := by
      ring
    rw [split]
    linarith

end Normal
