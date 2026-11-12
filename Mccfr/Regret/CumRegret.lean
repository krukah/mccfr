import Mccfr.Regret.Gain

namespace Regret

variable {Edge : Type*} [CfrEdge Edge]

/-- Total gain over the first `epochs` rounds of `policies` against `cfactual`. Rust: `Profile::cum_regret`. -/
noncomputable def
  cumRegret
    (policies : ℕ → Policy Edge)
    (cfactual : ℕ → Edge → ℝ)
    (epochs : ℕ)
  :
    Edge → ℝ
  :=
    ∑ t ∈ Finset.range epochs, gain (policies t) (cfactual t)

theorem
  cumRegret_zero
    (policies : ℕ → Policy Edge)
    (cfactual : ℕ → Edge → ℝ)
  :
    cumRegret policies cfactual 0 = 0
  :=
    by
    simp [cumRegret]

theorem
  cumRegret_succ
    (policies : ℕ → Policy Edge)
    (cfactual : ℕ → Edge → ℝ)
    (epoch : ℕ)
  :
    cumRegret policies cfactual (epoch + 1) = cumRegret policies cfactual epoch + gain (policies epoch) (cfactual epoch)
  :=
    by
    simp [
      cumRegret,
      Finset.sum_range_succ]

end Regret
