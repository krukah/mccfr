import Mccfr.Regret.Matched
import Mccfr.Regret.Potential
namespace Regret

variable
  [Fintype E]

/-- Blackwell's bound on regret after `epochs` of instantaneous regrets spread within `range`: `range √(|E| epochs)`. -/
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

variable
  {range : ℝ}

theorem
  blackwell_nonneg
    (semipos : 0 ≤ range)
    (epochs  : ℕ)
  :
    0 ≤ blackwell E range epochs
  :=
    mul_nonneg semipos (Real.sqrt_nonneg _)

/-- A regret whose potential is within `range²|E| budget` stays below `range √(|E| budget)` on every edge; at
`budget = epochs` that is Blackwell's bound. -/
theorem
  le_blackwell_of_potential_le
    {regret  : Weights E}
    {budget  : ℝ}
    (semipos : 0 ≤ range)
    (bounded : potential regret ≤ range ^ 2 * (Fintype.card E * budget))
    (edge    : E)
  :
    regret edge ≤ range * √(Fintype.card E * budget)
  :=
    by
    rw [
      ← Real.sqrt_sq semipos,
      ← Real.sqrt_mul (sq_nonneg range)
    ]
    exact (le_sqrt_potential regret edge).trans (Real.sqrt_le_sqrt bounded)

variable
  [Nonempty E]

/-- One regret-matching epoch adds at most `|E| range²` to the potential. -/
theorem
  potential_add_instantaneousRegret_le
    (regret         : Weights E)
    {counterfactual : Weights E}
    (bounded        : Metric.diam (Set.range counterfactual) ≤ range)
  :
    potential (regret + instantaneousRegret (matching regret) counterfactual) ≤
    potential regret + Fintype.card E * range ^ 2
  :=
    by
    have expand := potential_add_le regret (instantaneousRegret (matching regret) counterfactual)
    have square := instantaneousRegret_dotProduct_instantaneousRegret_le (matching regret) bounded
    rw [
      dotProduct_instantaneousRegret,
      sum_posPart_mul_matching_dotProduct,
      sub_self
    ] at expand
    linarith

/-- A regret that starts at zero, grows each epoch at most by the instantaneous regret of regret matching on it, and
plays weighted values within `range` has potential within `range²|E|` times the summed squared weights. -/
theorem
  potential_le
    {policies       : ℕ → Simplex E}
    {counterfactual : ℕ → Weights E}
    (regret         : ℕ → Weights E)
    (zero           : regret 0 = 0)
    (grows          :
      ∀ t, potential (regret (t + 1)) ≤ potential (regret t + instantaneousRegret (policies t) (counterfactual t)))
    (played         : ∀ t, policies t = matching (regret t))
    {weights        : ℕ → ℝ}
    (bounded        : ∀ t, Metric.diam (Set.range (counterfactual t)) ≤ |weights t| * range)
    (epochs         : ℕ)
  :
    potential (regret epochs) ≤
    range ^ 2 * (Fintype.card E * ∑ t ∈ Finset.range epochs, weights t ^ 2)
  :=
    by
    induction epochs with
    | zero =>
      simp [
        potential,
        zero
      ]
    | succ epoch previous =>
      have step := potential_add_instantaneousRegret_le (regret epoch) (bounded epoch)
      rw [
        ← played epoch,
          mul_pow,
          sq_abs
      ] at step
      rw [Finset.sum_range_succ]
      linarith [grows epoch]

/-- Regret matching keeps regret below `range √(|E| epochs)`: procedure (4.2) of [Hart & Mas-Colell 2000],
Theorem B, by the approachability condition of [Blackwell 1956], Theorem 1. -/
theorem
  cumulativeRegret_le
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (matched        : Matched policies counterfactual)
    (bounded        : ∀ t, Metric.diam (Set.range (counterfactual t)) ≤ range)
    (epochs         : ℕ)
    (edge           : E)
  :
    cumulativeRegret policies counterfactual epochs edge ≤
    blackwell E range epochs
  :=
    le_blackwell_of_potential_le (Metric.diam_nonneg.trans (bounded 0))
      (by simpa using (potential_le _ (cumulativeRegret_zero policies counterfactual)
        (fun t => (congrArg potential (cumulativeRegret_succ policies counterfactual t)).le) matched
        (weights := 1) (fun t => by simpa using bounded t) epochs)) edge

end Regret
