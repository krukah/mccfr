import Mccfr.Extensive.Solve.Blackwell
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
    ∑ info ∈ (myturn player : Finset I), 2 * bound * √(Fintype.card (Menu info) * epochs)
  :=
    by
    rw [
      regret,
      sum_gain_eq_sum_cumRegret
    ]
    exact Finset.sum_le_sum fun info _ => extensive.reach_mul_cumRegret_le comparator bounded info epochs

end Extensive
