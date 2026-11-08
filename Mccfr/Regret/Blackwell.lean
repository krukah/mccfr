import Mccfr.Regret.CumRegret
import Mccfr.Regret.Orthogonal
import Mccfr.Regret.Potential

namespace Regret

variable {Edge : Type*} [Fintype Edge] [Nonempty Edge]

/-- Each epoch adds at most `|Edge| range²` to the potential, since the cross term vanishes. -/
theorem potential_cumRegret_le (cfactual : ℕ → Edge → ℝ) {range : ℝ}
    (bounded : ∀ epoch edge other, |cfactual epoch edge - cfactual epoch other| ≤ range) (epochs : ℕ) :
    potential (cumRegret cfactual epochs) ≤ epochs * (Fintype.card Edge * range ^ 2) := by
  induction epochs with
  | zero => simp [potential, cumRegret]
  | succ epoch previous =>
    set delta := gain (iteratedStrategy (cumRegret cfactual epoch)) (cfactual epoch)
    have step : delta ⬝ᵥ delta ≤ Fintype.card Edge * range ^ 2 := by
      have bound edge : delta edge * delta edge ≤ range ^ 2 := by
        rw [← abs_mul_abs_self, sq]
        exact mul_self_le_mul_self (abs_nonneg _)
          (gain_abs_le (iteratedStrategy_nonneg _) (iteratedStrategy_sum _) (bounded epoch) edge)
      simpa [dotProduct] using Finset.sum_le_sum fun edge (_ : edge ∈ Finset.univ) => bound edge
    calc potential (cumRegret cfactual (epoch + 1))
        ≤ potential (cumRegret cfactual epoch) + 2 * ((cumRegret cfactual epoch)⁺ ⬝ᵥ delta) + delta ⬝ᵥ delta :=
          potential_add_le _ _
      _ ≤ (epoch + 1 : ℕ) * (Fintype.card Edge * range ^ 2) := by
          rw [iteratedStrategy_orthogonal]
          push_cast
          linarith

/-- Blackwell: regret matching keeps cumulative regret below `range √(|Edge| epochs)`. -/
theorem cumRegret_le (cfactual : ℕ → Edge → ℝ) {range : ℝ}
    (bounded : ∀ epoch edge other, |cfactual epoch edge - cfactual epoch other| ≤ range) (epochs : ℕ)
    (edge : Edge) : cumRegret cfactual epochs edge ≤ range * √(Fintype.card Edge * epochs) := by
  have nonneg : 0 ≤ range := by simpa using bounded 0 edge edge
  calc cumRegret cfactual epochs edge
      ≤ (cumRegret cfactual epochs)⁺ edge := le_posPart _
    _ = √((cumRegret cfactual epochs)⁺ edge * (cumRegret cfactual epochs)⁺ edge) :=
        (Real.sqrt_mul_self (posPart_nonneg _)).symm
    _ ≤ √(potential (cumRegret cfactual epochs)) := Real.sqrt_le_sqrt (posPart_mul_self_le_potential _ edge)
    _ ≤ √(epochs * (Fintype.card Edge * range ^ 2)) :=
        Real.sqrt_le_sqrt (potential_cumRegret_le cfactual bounded epochs)
    _ = range * √(Fintype.card Edge * epochs) := by
        rw [show (epochs : ℝ) * (Fintype.card Edge * range ^ 2) = range ^ 2 * (Fintype.card Edge * epochs) by ring,
          Real.sqrt_mul (sq_nonneg range), Real.sqrt_sq nonneg]

end Regret
