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

/-- What a run's budget averages to at `player`: Blackwell's bound plus each infoset's noise's root-epochs growth. -/
noncomputable def
  rate
    (bound  : ℝ)
    (epochs : ℕ)
    (player : P)
  :
    ℝ
  :=
    blackwell I bound epochs player +
    ∑ info ∈ (myturn player : Finset I), Fintype.card (Menu info) * (4 * bound * √epochs)

/-- The rate is linear in the bound. -/
theorem
  rate_div
    (bound  : ℝ)
    (floor  : ℝ)
    (epochs : ℕ)
    (player : P)
  :
    rate I (bound / floor) epochs player = rate I bound epochs player / floor
  :=
    by
    simp only [
      rate,
      blackwell,
      Regret.blackwell,
      add_div,
      Finset.sum_div
    ]
    congr 1
    · exact Finset.sum_congr rfl fun info _ => by ring
    · exact Finset.sum_congr rfl fun info _ => by ring

end Extensive
