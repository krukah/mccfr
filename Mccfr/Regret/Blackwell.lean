import Mccfr.Regret.Cumulative
import Mccfr.Regret.Orthogonal
import Mccfr.Regret.Potential

namespace Regret

variable {A : Type*} [Fintype A] [Nonempty A]

/-- Each round adds at most `|A| Δ²` to the potential, since the cross term vanishes. -/
theorem potential_cumulative_le (u : ℕ → A → ℝ) {Δ : ℝ} (hu : ∀ t a b, |u t a - u t b| ≤ Δ)
    (T : ℕ) : potential (cumulative u T) ≤ T * (Fintype.card A * Δ ^ 2) := by
  induction T with
  | zero => simp [potential, cumulative]
  | succ t ih =>
    set r := instant (matching (cumulative u t)) (u t)
    have step : r ⬝ᵥ r ≤ Fintype.card A * Δ ^ 2 := by
      have bound a : r a * r a ≤ Δ ^ 2 := by
        rw [← abs_mul_abs_self, sq]
        exact mul_self_le_mul_self (abs_nonneg _)
          (instant_abs_le (matching_nonneg _) (matching_sum _) (hu t) a)
      simpa [dotProduct] using Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => bound a
    calc potential (cumulative u (t + 1))
        ≤ potential (cumulative u t) + 2 * ((cumulative u t)⁺ ⬝ᵥ r) + r ⬝ᵥ r :=
          potential_add_le _ _
      _ ≤ (t + 1 : ℕ) * (Fintype.card A * Δ ^ 2) := by
          rw [matching_orthogonal]
          push_cast
          linarith

/-- Blackwell: regret matching keeps cumulative regret below `Δ √(|A| T)`. -/
theorem cumulative_le (u : ℕ → A → ℝ) {Δ : ℝ} (hu : ∀ t a b, |u t a - u t b| ≤ Δ) (T : ℕ)
    (a : A) : cumulative u T a ≤ Δ * √(Fintype.card A * T) := by
  have hΔ : 0 ≤ Δ := by simpa using hu 0 a a
  calc cumulative u T a
      ≤ (cumulative u T)⁺ a := le_posPart _
    _ = √((cumulative u T)⁺ a * (cumulative u T)⁺ a) := (Real.sqrt_mul_self (posPart_nonneg _)).symm
    _ ≤ √(potential (cumulative u T)) := Real.sqrt_le_sqrt (posPart_mul_self_le_potential _ a)
    _ ≤ √(T * (Fintype.card A * Δ ^ 2)) := Real.sqrt_le_sqrt (potential_cumulative_le u hu T)
    _ = Δ * √(Fintype.card A * T) := by
        rw [show (T : ℝ) * (Fintype.card A * Δ ^ 2) = Δ ^ 2 * (Fintype.card A * T) by ring,
          Real.sqrt_mul (sq_nonneg Δ), Real.sqrt_sq hΔ]

end Regret
