import Mccfr.Regret.CumRegret
import Mccfr.Regret.Orthogonal
import Mccfr.Regret.Potential

namespace Regret

open Fintype

variable {Edge : Type*} [CfrEdge Edge] [Nonempty Edge]

/-- Each epoch adds at most `|Edge| range²` to the potential, since the cross term vanishes. -/
theorem
  potential_cumRegret_le
    (policies : ℕ → Policy Edge)
    (cfactual : ℕ → Edge → ℝ)
    (matched : ∀ t, policies t = iteratedStrategy (cumRegret policies cfactual t))
    {range : ℝ}
    (bounded : ∀ t e e', |cfactual t e - cfactual t e'| ≤ range)
    (epochs : ℕ)
  :
    potential (cumRegret policies cfactual epochs) ≤ epochs * (card Edge * range ^ 2)
  :=
    by
    induction epochs with
    | zero =>
      simp [
        potential,
        cumRegret_zero]
    | succ epoch previous =>
      rw [cumRegret_succ]
      have orthogonal : (cumRegret policies cfactual epoch)⁺ ⬝ᵥ gain (policies epoch) (cfactual epoch) = 0 := by
        rw [matched epoch]
        exact iteratedStrategy_orthogonal _ (cfactual epoch)
      set regret := cumRegret policies cfactual epoch
      set delta := gain (policies epoch) (cfactual epoch)
      have bound : ∀ e, delta e * delta e ≤ range ^ 2 := by
        intro edge
        rw [
          ← abs_mul_abs_self,
          sq]
        apply mul_self_le_mul_self (abs_nonneg _)
        exact gain_abs_le (policies epoch) (bounded epoch) edge
      have step : delta ⬝ᵥ delta ≤ card Edge * range ^ 2 := by
        calc delta ⬝ᵥ delta
          _ ≤ ∑ _ : Edge, range ^ 2 := by
            apply Finset.sum_le_sum
            intro edge _
            exact bound edge
          _ = card Edge * range ^ 2 := by
            simp
      calc potential (regret + delta)
        _ ≤ potential regret + 2 * (regret⁺ ⬝ᵥ delta) + delta ⬝ᵥ delta := by
          exact potential_add_le regret delta
        _ = potential regret + delta ⬝ᵥ delta := by
          rw [orthogonal]
          ring
        _ ≤ (epoch + 1 : ℕ) * (card Edge * range ^ 2) := by
          push_cast
          linarith

/-- Blackwell: regret matching keeps cumulative regret below `range √(|Edge| epochs)`. -/
theorem
  cumRegret_le
    (policies : ℕ → Policy Edge)
    (cfactual : ℕ → Edge → ℝ)
    (matched : ∀ t, policies t = iteratedStrategy (cumRegret policies cfactual t))
    {range : ℝ}
    (bounded : ∀ t e e', |cfactual t e - cfactual t e'| ≤ range)
    (epochs : ℕ)
    (edge : Edge)
  :
    cumRegret policies cfactual epochs edge ≤ range * √(card Edge * epochs)
  :=
    by
    have nonneg : 0 ≤ range := by
      simpa using bounded 0 edge edge
    set regret := cumRegret policies cfactual epochs
    calc regret edge
      _ ≤ regret⁺ edge := by
        exact le_posPart _
      _ = √(regret⁺ edge * regret⁺ edge) := by
        rw [Real.sqrt_mul_self (posPart_nonneg regret edge)]
      _ ≤ √(potential regret) := by
        apply Real.sqrt_le_sqrt
        exact posPart_mul_self_le_potential regret edge
      _ ≤ √(epochs * (card Edge * range ^ 2)) := by
        apply Real.sqrt_le_sqrt
        exact potential_cumRegret_le policies cfactual matched bounded epochs
      _ = √(range ^ 2 * (card Edge * epochs)) := by
        congr 1
        ring
      _ = range * √(card Edge * epochs) := by
        rw [
          Real.sqrt_mul (sq_nonneg range),
          Real.sqrt_sq nonneg]

end Regret
