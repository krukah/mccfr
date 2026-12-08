import Mccfr.Extensive.Blackwell.Allowance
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
    allowance I bound epochs (4 * bound * √epochs) player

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
    rw [
        rate,
        rate,
      ← allowance_div
    ]
    congr 1
    ring

end Extensive
