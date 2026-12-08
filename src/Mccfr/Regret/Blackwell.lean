import Mccfr.Regret.Matched
import Mccfr.Regret.Current
import Mccfr.Regret.Potential
namespace Regret

variable
  {E : Type*}
  [Fintype E]

/-- Blackwell's bound on regret after `epochs` of gains spread within `range`: `range √(|E| epochs)`. -/
noncomputable def
  blackwell
    (E      : Type*)
    [Fintype E]
    (range  : ℝ)
    (epochs : ℕ)
  :
    ℝ
  :=
    range * √(Fintype.card E * epochs)

theorem
  blackwell_nonneg
    {range   : ℝ}
    (semipos : 0 ≤ range)
    (epochs  : ℕ)
  :
    0 ≤ blackwell E range epochs
  :=
    by
    rw [blackwell]
    positivity

/-- The bound is the root of the potential's budget. -/
theorem
  sqrt_sq_mul_eq_blackwell
    {range   : ℝ}
    (semipos : 0 ≤ range)
    (epochs  : ℕ)
  :
    √(range ^ 2 * (Fintype.card E * epochs)) = blackwell E range epochs
  :=
    by
    rw [
      blackwell,
      Real.sqrt_mul (sq_nonneg range),
      Real.sqrt_sq semipos
    ]

/-- A regret whose potential is within Blackwell's budget stays below Blackwell's bound on every edge. -/
theorem
  le_blackwell_of_potential_le
    {regret  : Weights E}
    {range   : ℝ}
    (semipos : 0 ≤ range)
    {epochs  : ℕ}
    (budget  : potential regret ≤ range ^ 2 * (Fintype.card E * epochs))
    (edge    : E)
  :
    regret edge ≤ blackwell E range epochs
  :=
    (le_sqrt_potential regret edge).trans
      ((Real.sqrt_le_sqrt budget).trans_eq (sqrt_sq_mul_eq_blackwell semipos epochs))

variable
  [Nonempty E]

/-- One regret-matching epoch adds at most `|E| range²` to the potential. -/
theorem
  potential_add_gain_le
    (regret         : Weights E)
    {counterfactual : Weights E}
    {range          : ℝ}
    (bounded        : Metric.diam (Set.range counterfactual) ≤ range)
  :
    potential (regret + gain (current regret) counterfactual) ≤
    potential regret + Fintype.card E * range ^ 2
  :=
    by
    have expand := potential_add_le regret (gain (current regret) counterfactual)
    have square := gain_dotProduct_gain_le (current regret) bounded
    rw [posPart_dotProduct_gain_current] at expand
    linarith

/-- Regret matching on weighted values adds at most `|E| range²` times the squared weight to the potential each
epoch. -/
theorem
  potential_cumRegret_smul_le
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (weights        : ℕ → ℝ)
    (matched        : Matched policies (fun t => weights t • counterfactual t))
    {range          : ℝ}
    (bounded        : ∀ t, Metric.diam (Set.range (counterfactual t)) ≤ range)
    (epochs         : ℕ)
  :
    potential (cumRegret policies (fun t => weights t • counterfactual t) epochs) ≤
    range ^ 2 * (Fintype.card E * ∑ t ∈ Finset.range epochs, weights t ^ 2)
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
        matched epoch,
        Finset.sum_range_succ
      ]
      have step := potential_add_gain_le
        (cumRegret policies (fun t => weights t • counterfactual t) epoch)
        (Weights.diam_range_smul_le (weights epoch) (bounded epoch))
      rw [
        mul_pow,
        sq_abs
      ] at step
      linarith

theorem
  potential_cumRegret_le
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (matched        : Matched policies counterfactual)
    {range          : ℝ}
    (bounded        : ∀ t, Metric.diam (Set.range (counterfactual t)) ≤ range)
    (epochs         : ℕ)
  :
    potential (cumRegret policies counterfactual epochs) ≤
    range ^ 2 * (Fintype.card E * epochs)
  :=
    by
    simpa using potential_cumRegret_smul_le policies counterfactual (fun _ => 1) (by simpa using matched) bounded epochs

/-- Regret matching keeps regret below `range √(|E| epochs)`: procedure (4.2) of [Hart & Mas-Colell 2000],
Theorem B, by the approachability condition of [Blackwell 1956], Theorem 1. -/
theorem
  cumRegret_le
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (matched        : Matched policies counterfactual)
    {range          : ℝ}
    (bounded        : ∀ t, Metric.diam (Set.range (counterfactual t)) ≤ range)
    (epochs         : ℕ)
    (edge           : E)
  :
    cumRegret policies counterfactual epochs edge ≤
    blackwell E range epochs
  :=
    le_blackwell_of_potential_le (Metric.diam_nonneg.trans (bounded 0))
      (potential_cumRegret_le policies counterfactual matched bounded epochs) edge

end Regret
