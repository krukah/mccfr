import Mccfr.Extensive.Trace.Confidence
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

/-- The players' confidence bounds at `risk` after `epochs`, summed: what MCCFR's average is exploitable by,
except with probability `risk`, times `epochs`. -/
noncomputable def
  confidenceBound
    (bound  : ℝ)
    (epochs : ℕ)
    (risk   : ℝ)
  :
    ℝ
  :=
    ∑ player : P, confidence I bound epochs risk player

end Extensive
