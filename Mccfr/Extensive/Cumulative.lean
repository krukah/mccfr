import Mccfr.Extensive.Decompose
import Mccfr.Extensive.Gain
import Mccfr.Regret.CumRegret
namespace Extensive

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]
  [Fintype Info]
  [DecidableEq Info]

/-- A deviation's summed gain is each infoset's cumulative regret, seen through the comparator. -/
theorem
  sum_gain_eq_sum_cumRegret
    (extensive  : Extensive Info)
    (comparator : Strategy Info)
    (seat       : Fin 2)
    (strategies : ℕ → Strategy Info)
    (epochs     : ℕ)
  :
    ∑ t ∈ Finset.range epochs, extensive.gain comparator seat (strategies t) =
    ∑ info ∈ owned seat,
    comparator.reach (extensive.past info) *
    (comparator info).density ⬝ᵥ
    Regret.cumRegret (fun t => strategies t info) (fun t => extensive.flow (strategies t) info) epochs
  :=
    by
    simp only [
      gain,
      value_splice_sub,
      Regret.cumRegret,
      dotProduct_sum,
      Finset.mul_sum,
      Regret.density_dotProduct_gain
    ]
    exact Finset.sum_comm

end Extensive
