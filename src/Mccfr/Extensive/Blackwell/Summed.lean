import Mccfr.Extensive.Blackwell
namespace Extensive

variable
  (I : Type*)
  [Info I E P]
  [Fintype I]

/-- The players' regret bounds after `epochs`, summed: what vanilla CFR's average is Nash up to, times `epochs`. -/
noncomputable def
  summedBlackwell
    (bound  : ℝ)
    (epochs : ℕ)
  :
    ℝ
  :=
    ∑ player : P, blackwell I bound epochs player

end Extensive
