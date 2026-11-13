import Mccfr.Policy.AveragedStrategy

namespace Normal
variable {Hero Vill : Type*} [CfrEdge Vill]

/-- Value of each hero edge against `vill`. Rust: `Flow::cfactual_value`. -/
def
  cfactual
    (payoff : Hero → Vill → ℝ)
    (vill : Policy Vill)
  :
    Hero → ℝ
  :=
    fun h => ∑ v, vill.density v * payoff h v

theorem
  cfactual_averagedStrategy
    (payoff : Hero → Vill → ℝ)
    (vills : ℕ → Policy Vill)
    {epochs : ℕ}
    (positive : 0 < epochs)
  :
    cfactual payoff (Policy.averagedStrategy vills epochs positive)
      = (epochs : ℝ)⁻¹ • ∑ t ∈ Finset.range epochs, cfactual payoff (vills t)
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
      Finset.sum_mul
    ]
    rw [Finset.sum_comm]
    simp only [mul_assoc]

/-- Two hero edges differ in value by at most twice `bound`. -/
theorem
  cfactual_sub_abs_le
    (payoff : Hero → Vill → ℝ)
    {bound : ℝ}
    (bounded : ∀ h v, |payoff h v| ≤ bound)
    (vill : Policy Vill)
    (edge : Hero)
    (edge' : Hero)
  :
    |cfactual payoff vill edge - cfactual payoff vill edge'| ≤ 2 * bound
  :=
    by
    calc |cfactual payoff vill edge - cfactual payoff vill edge'|
      _ = |∑ v, vill.density v * (payoff edge v - payoff edge' v)| := by
        simp [
          cfactual,
          mul_sub,
          Finset.sum_sub_distrib
        ]
      _ ≤ ∑ v, |vill.density v * (payoff edge v - payoff edge' v)| := by
        exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ v, vill.density v * |payoff edge v - payoff edge' v| := by
        simp [
          abs_mul,
          abs_of_nonneg (vill.semipos _)
        ]
      _ ≤ ∑ v, vill.density v * (2 * bound) := by
        apply Finset.sum_le_sum
        intro other _
        apply mul_le_mul_of_nonneg_left _ (vill.semipos other)
        have former := abs_le.mp (bounded edge other)
        have latter := abs_le.mp (bounded edge' other)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      _ = 2 * bound := by
        rw [
          ← Finset.sum_mul,
            vill.unitary,
            one_mul
        ]

end Normal
