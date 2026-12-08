import Mccfr.Extensive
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

/-- Each edge's Azuma–Hoeffding deviation at `risk`, the risk split over every edge and both signs. -/
noncomputable def
  deviation
    (bound  : ℝ)
    (epochs : ℕ)
    (risk   : ℝ)
  :
    ℝ
  :=
    4 * bound * √(2 * epochs * Real.log (2 * Fintype.card (Choice I) / risk))

theorem
  deviation_nonneg
    {bound   : ℝ}
    (semipos : 0 ≤ bound)
    (epochs  : ℕ)
    (risk    : ℝ)
  :
    0 ≤ deviation I bound epochs risk
  :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)

end Extensive
