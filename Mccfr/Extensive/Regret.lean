import Mccfr.Extensive.Blackwell
import Mccfr.Extensive.Decompose
namespace Extensive

variable
  {Info : Type*}
  {Edge : Type*}
  [CfrEdge Edge]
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
    ∑ t ∈ Finset.range epochs,
    (extensive.game.value (comparator.splice (extensive.current t) seat) seat -
     extensive.game.value (extensive.current t) seat)

/-- Total regret is each infoset's cumulative regret, seen through the comparator. -/
theorem
  regret_eq
    (extensive  : Extensive Info)
    (comparator : Strategy Info)
    (seat       : Fin 2)
    (epochs     : ℕ)
  :
    extensive.regret comparator seat epochs =
    ∑ info ∈ owned seat,
    comparator.reach (extensive.past info) * (comparator info).density ⬝ᵥ
    Regret.cumRegret (fun t => extensive.current t info) (fun t => extensive.flow (extensive.current t) info) epochs
  :=
    by
    simp only [
      regret,
      value_splice_sub,
      Regret.cumRegret,
      dotProduct_sum,
      Finset.mul_sum,
      Regret.density_dotProduct_gain
    ]
    exact Finset.sum_comm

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
    rw [regret_eq]
    exact Finset.sum_le_sum fun info _ => extensive.reach_mul_cumRegret_le comparator bounded info epochs

end Extensive
