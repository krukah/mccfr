import Mccfr.Extensive.Blackwell
import Mccfr.Extensive.Cumulative
namespace Extensive

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]
  [Fintype Info]
  [DecidableEq Info]

/-- What `seat` would have gained over `epochs` of CFR by always playing `comparator`. -/
noncomputable def
  regret
    (extensive  : Extensive Info)
    (comparator : Strategy Info)
    (seat       : Fin 2)
    (epochs     : ℕ)
  :
    ℝ
  :=
    ∑ t ∈ Finset.range epochs, extensive.gain comparator seat (extensive.current t)

/-- Total regret is each infoset's cumulative regret, seen through the comparator. -/
theorem
  regret_eq_sum_cumRegret
    (extensive  : Extensive Info)
    (comparator : Strategy Info)
    (seat       : Fin 2)
    (epochs     : ℕ)
  :
    extensive.regret comparator seat epochs =
    ∑ info ∈ owned seat,
    comparator.reach (extensive.past info) *
    (comparator info).density ⬝ᵥ
    Regret.cumRegret (fun t => extensive.current t info) (fun t => extensive.flow (extensive.current t) info) epochs
  :=
    by
    exact extensive.sum_gain_eq_sum_cumRegret comparator seat extensive.current epochs

/-- Vanilla CFR: no fixed deviation gains a seat more than its infosets' Blackwell bounds. -/
theorem
  regret_le
    (extensive  : Extensive Info)
    (comparator : Strategy Info)
    (seat       : Fin 2)
    {bound      : ℝ}
    (bounded    : extensive.game.Bounded bound)
    (epochs     : ℕ)
  :
    extensive.regret comparator seat epochs ≤
    ∑ info ∈ (owned seat : Finset Info), 2 * bound * √(Fintype.card (Menu info) * epochs)
  :=
    by
    rw [regret_eq_sum_cumRegret]
    exact Finset.sum_le_sum fun info _ => extensive.reach_mul_cumRegret_le comparator bounded info epochs

end Extensive
