import Mccfr.Extensive.Blackwell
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

/-- What `player` may regret when every edge of its infosets is off by at most `slack`: Blackwell's bound, plus
`slack` per edge. A rate is the allowance at the expected noise; a confidence, at the noise's deviation. -/
noncomputable def
  allowance
    (bound  : ℝ)
    (epochs : ℕ)
    (slack  : ℝ)
    (player : P)
  :
    ℝ
  :=
    blackwell I bound epochs player +
    ∑ info ∈ (myturn player : Finset I), Fintype.card (Menu info) * slack

theorem
  allowance_nonneg
    {bound   : ℝ}
    (semipos : 0 ≤ bound)
    (epochs  : ℕ)
    {slack   : ℝ}
    (loose   : 0 ≤ slack)
    (player  : P)
  :
    0 ≤ allowance I bound epochs slack player
  :=
    by
    have doubled : 0 ≤ 2 * bound := by linarith
    exact add_nonneg
      (Finset.sum_nonneg fun info _ => Regret.blackwell_nonneg (E := Menu info) doubled epochs)
      (Finset.sum_nonneg fun info _ => mul_nonneg (Nat.cast_nonneg _) loose)

/-- The allowance is linear in the bound and the slack together. -/
theorem
  allowance_div
    (bound  : ℝ)
    (floor  : ℝ)
    (epochs : ℕ)
    (slack  : ℝ)
    (player : P)
  :
    allowance I (bound / floor) epochs (slack / floor) player = allowance I bound epochs slack player / floor
  :=
    by
    simp only [
      allowance,
      blackwell,
      Regret.blackwell,
      add_div,
      Finset.sum_div
    ]
    congr 1
    · exact Finset.sum_congr rfl fun info _ => by ring
    · exact Finset.sum_congr rfl fun info _ => by ring

end Extensive
