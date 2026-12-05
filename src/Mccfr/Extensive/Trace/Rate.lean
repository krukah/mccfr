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

end Extensive
