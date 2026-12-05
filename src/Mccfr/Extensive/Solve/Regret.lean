import Mccfr.Extensive.Solve.Blackwell
import Mccfr.Extensive.Cumulative
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]
  [Fintype I]
  [DecidableEq I]

/-- What `seat` would have gained over `epochs` of CFR by always playing `comparator`. -/
noncomputable def
  regret
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (seat       : Fin 2)
    (epochs     : ℕ)
  :
    ℝ
  :=
    ∑ t ∈ Finset.range epochs, extensive.gain comparator seat (extensive.current t)

/-- Vanilla CFR: no fixed deviation gains a seat more than its infosets' Blackwell bounds. -/
theorem
  regret_le
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (seat       : Fin 2)
    {bound      : ℝ}
    (bounded    : extensive.game.Bounded bound)
    (epochs     : ℕ)
  :
    extensive.regret comparator seat epochs ≤
    ∑ info ∈ (myturn seat : Finset I), 2 * bound * √(Fintype.card (Menu info) * epochs)
  :=
    by
    rw [
      regret,
      sum_gain_eq_sum_cumRegret
    ]
    exact Finset.sum_le_sum fun info _ => extensive.reach_mul_cumRegret_le comparator bounded info epochs

end Extensive
