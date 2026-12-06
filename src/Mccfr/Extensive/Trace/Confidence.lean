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
    allowance I bound epochs (4 * bound * √(2 * epochs * Real.log (2 * Fintype.card (Choice I) / risk))) player

end Extensive
