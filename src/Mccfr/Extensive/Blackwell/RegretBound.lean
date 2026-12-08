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

/-- The players' regret bounds after `epochs`, summed: what vanilla CFR's average is Nash up to, times `epochs`. -/
noncomputable def
  regretBound
    (bound  : ℝ)
    (epochs : ℕ)
  :
    ℝ
  :=
    ∑ player : P, blackwell I bound epochs player

end Extensive
