import Mccfr.Extensive.Blackwell.Allowance
import Mccfr.Extensive.Accumulates.Nash
import Mccfr.Extensive.Trace.Noise
import Mccfr.Extensive.Mccfr.Stored
namespace Extensive

variable
  [Info I E P]
  [Fintype I]
  (extensive : Extensive I)
  {sampler : Sampler I}
  {bound : ℝ}

/-- What a run may regret at `player`: Blackwell's bound plus each infoset's noise. -/
noncomputable def
  budget
    (bound  : ℝ)
    (epochs : ℕ)
    (run    : Trace I)
    (player : P)
  :
    ℝ
  :=
    blackwell I bound epochs player +
    ∑ info ∈ (infosetsOf player : Finset I), ∑ e, |extensive.noise epochs run info e|

/-- Along every run, no fixed deviation gains a player more than its budget. -/
theorem
  sum_deviationGain_le_budget
    (comparator : Strategy I)
    (player     : P)
    (bounded    : extensive.game.Bounded bound)
    (estimates  : extensive.Estimates bound sampler)
    (epochs     : ℕ)
    {run        : Trace I}
    (drawn      : run ∈ (extensive.trace sampler epochs).support)
  :
    ∑ t ∈ Finset.range epochs, extensive.deviationGain comparator player (run.played t) ≤
    extensive.budget bound epochs run player
  :=
    by
    have semipos   := extensive.game.bound_nonneg player bounded
    have trained   := extensive.memory_mem_support_mccfr sampler epochs drawn
    have contained := extensive.contained_mccfr estimates epochs run.memory trained
    have stored    := extensive.stored_le comparator player semipos epochs run.memory contained
    have split     :
        ∀ info,
          Regret.cumulativeRegret (fun t => run.played t info)
            (fun t => extensive.counterfactualTable (run.played t) info) epochs =
          run.memory.regret info + extensive.noise epochs run info :=
      fun info => (add_sub_cancel _ _).symm
    rw [
      sum_deviationGain_eq_sum_cumulativeRegret,
      budget
    ]
    simp only [
      split,
      dotProduct_add,
      mul_add,
      Finset.sum_add_distrib
    ]
    exact add_le_add stored (Finset.sum_le_sum fun info _ => comparator.reach_mul_dotProduct_le _ info _)

/-- Every MCCFR run's average is Nash up to its budgets over `epochs`. -/
theorem
  isNash_averageStrategy_trace
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (estimates : extensive.Estimates bound sampler)
    (epochs    : ℕ)
    [NeZero epochs]
    {run       : Trace I}
    (drawn     : run ∈ (extensive.trace sampler epochs).support)
  :
    extensive.IsNash
      ((∑ player, extensive.budget bound epochs run player) / epochs)
      run.memory.averageStrategy
  :=
    isNash_averageStrategy_of_accumulates heads zerosum (extensive.weighted_trace sampler epochs drawn)
      (extensive.budget bound epochs run)
      fun comparator player => extensive.sum_deviationGain_le_budget comparator player bounded estimates epochs drawn

end Extensive
