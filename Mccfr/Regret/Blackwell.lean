import Mccfr.Regret.CumRegret
import Mccfr.Regret.Orthogonal
import Mccfr.Regret.Potential

namespace Regret

variable {Edge : Type*} [Fintype Edge] [Nonempty Edge]

/-- Each epoch adds at most `|Edge| range²` to the potential, since the cross term vanishes. -/
theorem potential_cumRegret_le
    (cfactual : ℕ → Edge → ℝ)
    {range : ℝ}
    (bounded : ∀ epoch edge other, |cfactual epoch edge - cfactual epoch other| ≤ range)
    (epochs : ℕ) :
    potential (cumRegret cfactual epochs) ≤ epochs * (Fintype.card Edge * range ^ 2) := by
  induction epochs with
  | zero =>
    simp [potential, cumRegret]
  | succ epoch previous =>
    set regret := cumRegret cfactual epoch
    set delta := gain (iteratedStrategy regret) (cfactual epoch)
    have bound : ∀ edge, delta edge * delta edge ≤ range ^ 2 := by
      intro edge
      rw [
        ← abs_mul_abs_self,
        sq]
      apply mul_self_le_mul_self (abs_nonneg _)
      exact gain_abs_le (iteratedStrategy_nonneg _) (iteratedStrategy_sum _) (bounded epoch) edge
    have step : delta ⬝ᵥ delta ≤ Fintype.card Edge * range ^ 2 := by
      calc delta ⬝ᵥ delta
        _ ≤ ∑ _ : Edge, range ^ 2 := by
          apply Finset.sum_le_sum
          intro edge _
          exact bound edge
        _ = Fintype.card Edge * range ^ 2 := by
          simp
    calc potential (cumRegret cfactual (epoch + 1))
      _ ≤ potential regret + 2 * (regret⁺ ⬝ᵥ delta) + delta ⬝ᵥ delta := by
        exact potential_add_le regret delta
      _ = potential regret + delta ⬝ᵥ delta := by
        rw [iteratedStrategy_orthogonal]
        ring
      _ ≤ (epoch + 1 : ℕ) * (Fintype.card Edge * range ^ 2) := by
        push_cast
        linarith

/-- Blackwell: regret matching keeps cumulative regret below `range √(|Edge| epochs)`. -/
theorem cumRegret_le
    (cfactual : ℕ → Edge → ℝ)
    {range : ℝ}
    (bounded : ∀ epoch edge other, |cfactual epoch edge - cfactual epoch other| ≤ range)
    (epochs : ℕ)
    (edge : Edge) :
    cumRegret cfactual epochs edge ≤ range * √(Fintype.card Edge * epochs) := by
  have nonneg : 0 ≤ range := by
    simpa using bounded 0 edge edge
  set regret := cumRegret cfactual epochs
  calc regret edge
    _ ≤ regret⁺ edge := by
      exact le_posPart _
    _ = √(regret⁺ edge * regret⁺ edge) := by
      rw [Real.sqrt_mul_self (posPart_nonneg regret edge)]
    _ ≤ √(potential regret) := by
      apply Real.sqrt_le_sqrt
      exact posPart_mul_self_le_potential regret edge
    _ ≤ √(epochs * (Fintype.card Edge * range ^ 2)) := by
      apply Real.sqrt_le_sqrt
      exact potential_cumRegret_le cfactual bounded epochs
    _ = √(range ^ 2 * (Fintype.card Edge * epochs)) := by
      congr 1
      ring
    _ = range * √(Fintype.card Edge * epochs) := by
      rw [
        Real.sqrt_mul (sq_nonneg range),
        Real.sqrt_sq nonneg]

end Regret
