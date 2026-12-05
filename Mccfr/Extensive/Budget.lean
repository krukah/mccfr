import Mccfr.Extensive.Cumulative
import Mccfr.Extensive.Nash
import Mccfr.Extensive.Noise
import Mccfr.Extensive.Potential
import Mccfr.Extensive.Stored
import Mccfr.Extensive.Traced
import Mccfr.Strategy.DotProduct
namespace Extensive

universe u v

variable
  {Info : Type u}
  {Edge : Type v}
  [Fintype Edge]
  [CfrInfo Info Edge]
  [Fintype Info]
  [DecidableEq Info]
  [DecidableEq Edge]

/-- What a run may regret at `seat`: each infoset's Blackwell bound plus its noise. -/
noncomputable def
  budget
    (extensive : Extensive Info)
    (bound     : ℝ)
    (epochs    : ℕ)
    (run       : Trace Info)
    (seat      : Fin 2)
  :
    ℝ
  :=
    ∑ info ∈ (owned seat : Finset Info),
    (2 * bound * √(Fintype.card (Menu info) * epochs) +
     ∑ e, |extensive.noise epochs run info e|)

/-- Along every run, no fixed deviation gains a seat more than its budget. -/
theorem
  sum_gain_le_budget
    (extensive  : Extensive Info)
    (comparator : Strategy Info)
    (seat       : Fin 2)
    {bound      : ℝ}
    (bounded    : extensive.game.Bounded bound)
    (epochs     : ℕ)
    {run        : Trace Info}
    (drawn      : run ∈ (extensive.trace epochs).support)
  :
    ∑ t ∈ Finset.range epochs, extensive.gain comparator seat (run.played t) ≤
    extensive.budget bound epochs run seat
  :=
    by
    have semipos   := (abs_nonneg _).trans (extensive.game.abs_value_le comparator 0 bounded)
    have trained   := extensive.memory_mem_support_train epochs drawn
    have contained := extensive.potential_train_le bounded epochs run.memory trained
    have stored    := extensive.stored_le comparator seat semipos epochs run.memory contained
    have noisy     := Finset.sum_le_sum fun info (_ : info ∈ (owned seat : Finset Info)) =>
      comparator.reach_mul_dotProduct_le (extensive.past info) info (extensive.noise epochs run info)
    have split     : ∀ info,
        Regret.cumRegret (fun t => run.played t info) (fun t => extensive.flow (run.played t) info) epochs =
        run.memory.regret info + extensive.noise epochs run info :=
      fun info => (add_sub_cancel _ _).symm
    rw [
      sum_gain_eq_sum_cumRegret,
      budget,
      Finset.sum_add_distrib
    ]
    simp only [
      split,
      dotProduct_add,
      mul_add,
      Finset.sum_add_distrib
    ]
    exact add_le_add stored noisy

/-- Every MCCFR run's average is Nash up to its budgets over `epochs`. -/
theorem
  isNash_trace
    (extensive : Extensive Info)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
    {run       : Trace Info}
    (drawn     : run ∈ (extensive.trace epochs).support)
  :
    extensive.IsNash
      ((extensive.budget bound epochs run 0 +
        extensive.budget bound epochs run 1) / epochs)
      run.memory.average
  :=
    by
    exact isNash_average_of_weighted (extensive.weighted_trace epochs drawn) (extensive.budget bound epochs run)
      fun comparator seat => extensive.sum_gain_le_budget comparator seat bounded epochs drawn

end Extensive
