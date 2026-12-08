import Mccfr.Extensive.Bounded
import Mccfr.Extensive.Solve
import Mccfr.Regret.Matched
import Mccfr.Regret.Blackwell
import Mccfr.Extensive.Blackwell
import Mccfr.Extensive.Blackwell.Gain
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

/-- Vanilla CFR: no fixed deviation gains a player more than its infosets' Blackwell bounds. -/
theorem
  sum_gain_played_le
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (player     : P)
    {bound      : ℝ}
    (bounded    : extensive.game.Bounded bound)
    (epochs     : ℕ)
  :
    ∑ t ∈ Finset.range epochs, extensive.gain comparator player (extensive.played t) ≤
    blackwell I bound epochs player
  :=
    by
    have spread  := fun info t => extensive.diam_range_flow_le (extensive.played t) bounded info
    have matched : ∀ info,
      Regret.Matched (fun t => extensive.played t info) (fun t => extensive.flow (extensive.played t) info) :=
      fun info =>
        Regret.matched_of_eq_current (fun t => (extensive.solve t).regret info) rfl (fun _ => rfl) fun _ => rfl
    simpa using extensive.sum_mul_gain_le_mul_blackwell comparator player extensive.played (fun _ => 1) epochs
      bounded zero_le_one epochs
      fun info a => by simpa using Regret.cumRegret_le _ _ (matched info) (spread info) epochs a

end Extensive
