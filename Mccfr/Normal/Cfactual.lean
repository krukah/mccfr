import Mccfr.Policy.AveragedStrategy

namespace Normal

variable {Hero Villain : Type*} [CfrEdge Villain]

/-- Each hero edge's value against `villain`. Rust: `Flow::cfactual_value`. -/
def
  cfactual
    (payoff : Hero → Villain → ℝ)
    (villain : Policy Villain)
  :
    Hero → ℝ
  :=
    fun h => ∑ v, villain v * payoff h v

theorem
  cfactual_averagedStrategy
    (payoff : Hero → Villain → ℝ)
    (villains : ℕ → Policy Villain)
    {epochs : ℕ}
    (positive : 0 < epochs)
  :
    cfactual payoff (Policy.averagedStrategy villains epochs positive)
      = (epochs : ℝ)⁻¹ • ∑ t ∈ Finset.range epochs, cfactual payoff (villains t)
  :=
    by
    funext edge
    simp only [
      cfactual,
      Policy.averagedStrategy,
      Pi.smul_apply,
      Finset.sum_apply,
      smul_eq_mul,
      Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]

/-- Two hero edges differ in value by at most twice the payoff bound. -/
theorem
  cfactual_sub_abs_le
    (payoff : Hero → Villain → ℝ)
    {bound : ℝ}
    (bounded : ∀ h v, |payoff h v| ≤ bound)
    (villain : Policy Villain)
    (edge : Hero)
    (edge' : Hero)
  :
    |cfactual payoff villain edge - cfactual payoff villain edge'| ≤ 2 * bound
  :=
    by
    calc |cfactual payoff villain edge - cfactual payoff villain edge'|
      _ = |∑ v, villain v * (payoff edge v - payoff edge' v)| := by
        simp [
          cfactual,
          mul_sub,
          Finset.sum_sub_distrib]
      _ ≤ ∑ v, |villain v * (payoff edge v - payoff edge' v)| := by
        exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ v, villain v * |payoff edge v - payoff edge' v| := by
        simp [
          abs_mul,
          abs_of_nonneg (villain.nonneg _)]
      _ ≤ ∑ v, villain v * (2 * bound) := by
        apply Finset.sum_le_sum
        intro other _
        apply mul_le_mul_of_nonneg_left _ (villain.nonneg other)
        have left := abs_le.mp (bounded edge other)
        have right := abs_le.mp (bounded edge' other)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      _ = 2 * bound := by
        rw [
          ← Finset.sum_mul,
          villain.normalized,
          one_mul]

end Normal
