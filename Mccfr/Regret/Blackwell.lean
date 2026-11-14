import Mccfr.Regret.CumRegret
import Mccfr.Regret.Orthogonal
import Mccfr.Regret.Potential
namespace Regret

variable
  {Edge : Type*}
  [CfrEdge Edge]
  [Nonempty Edge]

/-- One regret-matching epoch adds at most `|Edge| range²` to the potential. -/
theorem
  potential_add_gain_le
    (regret   : Weights Edge)
    {cfactual : Weights Edge}
    {range    : ℝ}
    (bounded  : ∀ e e', |cfactual e - cfactual e'| ≤ range)
  :
    potential (regret + gain (iteratedStrategy regret) cfactual) ≤ potential regret + Fintype.card Edge * range ^ 2
  :=
    by
    have expand := potential_add_le regret (gain (iteratedStrategy regret) cfactual)
    have square := gain_dotProduct_gain_le (iteratedStrategy regret) bounded
    rw [iteratedStrategy_orthogonal] at expand
    linarith

theorem
  potential_cumRegret_le
    (policies : ℕ → Simplex Edge)
    (cfactual : ℕ → Weights Edge)
    (matched  : ∀ t, policies t = iteratedStrategy (cumRegret policies cfactual t))
    {range    : ℝ}
    (bounded  : ∀ t e e', |cfactual t e - cfactual t e'| ≤ range)
    (epochs   : ℕ)
  :
    potential (cumRegret policies cfactual epochs) ≤ range ^ 2 * (Fintype.card Edge * epochs)
  :=
    by
    induction epochs with
    | zero =>
      simp [
        potential,
        cumRegret_zero
      ]
    | succ epoch previous =>
      rw [
        cumRegret_succ,
        matched epoch
      ]
      have step := potential_add_gain_le (cumRegret policies cfactual epoch) (bounded epoch)
      push_cast
      linarith

/-- Blackwell: regret matching keeps regret below `range √(|Edge| epochs)`. -/
theorem
  cumRegret_le
    (policies : ℕ → Simplex Edge)
    (cfactual : ℕ → Weights Edge)
    (matched  : ∀ t, policies t = iteratedStrategy (cumRegret policies cfactual t))
    {range    : ℝ}
    (bounded  : ∀ t e e', |cfactual t e - cfactual t e'| ≤ range)
    (epochs   : ℕ)
    (edge     : Edge)
  :
    cumRegret policies cfactual epochs edge ≤ range * √(Fintype.card Edge * epochs)
  :=
    by
    have semipos : 0 ≤ range := by simpa using bounded 0 edge edge
    calc cumRegret policies cfactual epochs edge
      _ ≤ √(potential (cumRegret policies cfactual epochs)) := by exact le_sqrt_potential _ edge
      _ ≤ √(range ^ 2 * (Fintype.card Edge * epochs)) := by
        exact Real.sqrt_le_sqrt (potential_cumRegret_le policies cfactual matched bounded epochs)
      _ = range * √(Fintype.card Edge * epochs) := by
        rw [
          Real.sqrt_mul (sq_nonneg range),
          Real.sqrt_sq semipos
        ]

end Regret
