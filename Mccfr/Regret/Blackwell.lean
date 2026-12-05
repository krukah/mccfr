import Mccfr.Regret.Matched
import Mccfr.Regret.Orthogonal
import Mccfr.Regret.Potential
namespace Regret

variable
  {E : Type*}
  [Fintype E]
  [Nonempty E]

/-- One regret-matching epoch adds at most `|E| range²` to the potential. -/
theorem
  potential_add_gain_le
    (regret   : Weights E)
    {cfactual : Weights E}
    {range    : ℝ}
    (bounded  : ∀ e e', |cfactual e - cfactual e'| ≤ range)
  :
    potential (regret + gain (current regret) cfactual) ≤
    potential regret + Fintype.card E * range ^ 2
  :=
    by
    have expand := potential_add_le regret (gain (current regret) cfactual)
    have square := gain_dotProduct_gain_le (current regret) bounded
    rw [posPart_dotProduct_gain_current] at expand
    linarith

theorem
  potential_cumRegret_le
    (policies : ℕ → Simplex E)
    (cfactual : ℕ → Weights E)
    (matched  : Matched policies cfactual)
    {range    : ℝ}
    (bounded  : ∀ t e e', |cfactual t e - cfactual t e'| ≤ range)
    (epochs   : ℕ)
  :
    potential (cumRegret policies cfactual epochs) ≤
    range ^ 2 * (Fintype.card E * epochs)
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

/-- Blackwell: regret matching keeps regret below `range √(|E| epochs)`. -/
theorem
  cumRegret_le
    (policies : ℕ → Simplex E)
    (cfactual : ℕ → Weights E)
    (matched  : Matched policies cfactual)
    {range    : ℝ}
    (bounded  : ∀ t e e', |cfactual t e - cfactual t e'| ≤ range)
    (epochs   : ℕ)
    (edge     : E)
  :
    cumRegret policies cfactual epochs edge ≤
    range * √(Fintype.card E * epochs)
  :=
    by
    have semipos : 0 ≤ range := by simpa using bounded 0 edge edge
    calc cumRegret policies cfactual epochs edge
      _ ≤ √(potential (cumRegret policies cfactual epochs)) := by exact le_sqrt_potential _ edge
      _ ≤ √(range ^ 2 * (Fintype.card E * epochs)) := by
        exact Real.sqrt_le_sqrt (potential_cumRegret_le policies cfactual matched bounded epochs)
      _ = range * √(Fintype.card E * epochs) := by
        rw [
          Real.sqrt_mul (sq_nonneg range),
          Real.sqrt_sq semipos
        ]

end Regret
