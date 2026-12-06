import Mccfr.Extensive.Trace.Budget
namespace Extensive

variable
  (I : Type*)
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [Fintype I]

/-- What a run's budget stays within at `player`, except with probability `risk`: Blackwell's bound plus each
edge's Azuma–Hoeffding deviation, the risk split over every edge and both signs. -/
noncomputable def
  confidence
    (bound  : ℝ)
    (epochs : ℕ)
    (risk   : ℝ)
    (player : P)
  :
    ℝ
  :=
    blackwell I bound epochs player +
    ∑ info ∈ (myturn player : Finset I),
    Fintype.card (Menu info) * (4 * bound * √(2 * epochs * Real.log (2 * Fintype.card (Choice I) / risk)))

theorem
  confidence_nonneg
    {bound   : ℝ}
    (semipos : 0 ≤ bound)
    (epochs  : ℕ)
    (risk    : ℝ)
    (player  : P)
  :
    0 ≤ confidence I bound epochs risk player
  :=
    by
    have doubled : 0 ≤ 2 * bound := by linarith
    have quartic : 0 ≤ 4 * bound := by linarith
    exact add_nonneg
      (Finset.sum_nonneg fun info _ => Regret.blackwell_nonneg (E := Menu info) doubled epochs)
      (Finset.sum_nonneg fun info _ =>
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg quartic (Real.sqrt_nonneg _)))

variable
  {I}
  [DecidableEq I]

/-- A run whose noise stays within the deviation at every edge keeps its budget within its confidence. -/
theorem
  budget_le_confidence
    (extensive : Extensive I)
    (bound     : ℝ)
    (epochs    : ℕ)
    (run       : Trace I)
    (player    : P)
    (risk      : ℝ)
    (quiet     : ∀ info e,
      |extensive.noise epochs run info e| ≤
      4 * bound * √(2 * epochs * Real.log (2 * Fintype.card (Choice I) / risk)))
  :
    extensive.budget bound epochs run player ≤ confidence I bound epochs risk player
  :=
    by
    refine add_le_add le_rfl (Finset.sum_le_sum fun info _ => ?_)
    calc ∑ e, |extensive.noise epochs run info e|
      _ ≤ ∑ _ : Menu info, 4 * bound * √(2 * epochs * Real.log (2 * Fintype.card (Choice I) / risk)) :=
        Finset.sum_le_sum fun e _ => quiet info e
      _ = _ := by
        simp

end Extensive
