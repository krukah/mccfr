import Mccfr.Extensive.Trace.Rate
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

/-- The players' rates after `epochs`, summed: what MCCFR's average is exploitable by in expectation, times
`epochs`. -/
noncomputable def
  expectedBound
    (bound  : ℝ)
    (epochs : ℕ)
  :
    ℝ
  :=
    ∑ player : P, rate I bound epochs player

/-- The expected bound is linear in the bound. -/
theorem
  expectedBound_div
    (bound  : ℝ)
    (floor  : ℝ)
    (epochs : ℕ)
  :
    expectedBound I (bound / floor) epochs = expectedBound I bound epochs / floor
  :=
    by
    simp only [
      expectedBound,
      rate,
      mul_div_assoc',
      div_mul_eq_mul_div,
      allowance_div,
      Finset.sum_div
    ]

end Extensive
