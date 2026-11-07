import Mccfr.Regret.CumRegret
import Mccfr.Regret.Orthogonal
import Mccfr.Regret.Potential

namespace Regret

variable {A : Type*} [Fintype A] [Nonempty A]

/-- Each round adds at most `|A| Δ²` to the potential, since the cross term vanishes. -/
theorem potential_cumRegret_le (u : ℕ → A → ℝ) {Δ : ℝ} (hu : ∀ t a b, |u t a - u t b| ≤ Δ)
    (T : ℕ) : potential (cumRegret u T) ≤ T * (Fintype.card A * Δ ^ 2) := by
  induction T with
  | zero => simp [potential, cumRegret]
  | succ t ih =>
    set r := gain (iteratedStrategy (cumRegret u t)) (u t)
    have step : r ⬝ᵥ r ≤ Fintype.card A * Δ ^ 2 := by
      have bound a : r a * r a ≤ Δ ^ 2 := by
        rw [← abs_mul_abs_self, sq]
        exact mul_self_le_mul_self (abs_nonneg _)
          (gain_abs_le (iteratedStrategy_nonneg _) (iteratedStrategy_sum _) (hu t) a)
      simpa [dotProduct] using Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => bound a
    calc potential (cumRegret u (t + 1))
        ≤ potential (cumRegret u t) + 2 * ((cumRegret u t)⁺ ⬝ᵥ r) + r ⬝ᵥ r :=
          potential_add_le _ _
      _ ≤ (t + 1 : ℕ) * (Fintype.card A * Δ ^ 2) := by
          rw [iteratedStrategy_orthogonal]
          push_cast
          linarith

/-- Blackwell: regret matching keeps cumulative regret below `Δ √(|A| T)`. -/
theorem cumRegret_le (u : ℕ → A → ℝ) {Δ : ℝ} (hu : ∀ t a b, |u t a - u t b| ≤ Δ) (T : ℕ)
    (a : A) : cumRegret u T a ≤ Δ * √(Fintype.card A * T) := by
  have hΔ : 0 ≤ Δ := by simpa using hu 0 a a
  calc cumRegret u T a
      ≤ (cumRegret u T)⁺ a := le_posPart _
    _ = √((cumRegret u T)⁺ a * (cumRegret u T)⁺ a) := (Real.sqrt_mul_self (posPart_nonneg _)).symm
    _ ≤ √(potential (cumRegret u T)) := Real.sqrt_le_sqrt (posPart_mul_self_le_potential _ a)
    _ ≤ √(T * (Fintype.card A * Δ ^ 2)) := Real.sqrt_le_sqrt (potential_cumRegret_le u hu T)
    _ = Δ * √(Fintype.card A * T) := by
        rw [show (T : ℝ) * (Fintype.card A * Δ ^ 2) = Δ ^ 2 * (Fintype.card A * T) by ring,
          Real.sqrt_mul (sq_nonneg Δ), Real.sqrt_sq hΔ]

end Regret
