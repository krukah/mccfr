import Mccfr.Extensive.Bounded
import Mccfr.Extensive.Solve.Matched
import Mccfr.Regret.Blackwell
import Mccfr.Extensive.Blackwell
import Mccfr.Extensive.Cumulative
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [Fintype I]
  [DecidableEq I]

/-- What `player` would have gained over `epochs` of CFR by always playing `comparator`. -/
noncomputable def
  regret
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (player     : P)
    (epochs     : ℕ)
  :
    ℝ
  :=
    ∑ t ∈ Finset.range epochs, extensive.gain comparator player (extensive.played t)

/-- Vanilla CFR: no fixed deviation gains a player more than its infosets' Blackwell bounds. -/
theorem
  regret_le
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (player     : P)
    {bound      : ℝ}
    (bounded    : extensive.game.Bounded bound)
    (epochs     : ℕ)
  :
    extensive.regret comparator player epochs ≤
    blackwell I bound epochs player
  :=
    by
    have spread := fun info t => extensive.diam_range_flow_le (extensive.played t) bounded info
    exact extensive.sum_gain_le_of_forall_cumRegret_le comparator player extensive.played epochs
      (fun info => Regret.blackwell_nonneg (E := Menu info) (Metric.diam_nonneg.trans (spread info 0)) epochs)
      fun info a => Regret.cumRegret_le _ _ (extensive.matched_current info) (spread info) epochs a

end Extensive
