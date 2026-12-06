import Mccfr.Extensive.Cumulative
import Mccfr.Extensive.Blackwell.Allowance
import Mccfr.Extensive.Weighted.Nash
import Mccfr.Extensive.Trace.Noise
import Mccfr.Extensive.Train.Potential
import Mccfr.Extensive.Train.Stored
import Mccfr.Extensive.Trace.Weighted
import Mccfr.Strategy.DotProduct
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

/-- What a run may regret at `player`: Blackwell's bound plus each infoset's noise. -/
noncomputable def
  budget
    (extensive : Extensive I)
    (bound     : ℝ)
    (epochs    : ℕ)
    (run       : Trace I)
    (player    : P)
  :
    ℝ
  :=
    blackwell I bound epochs player +
    ∑ info ∈ (myturn player : Finset I), ∑ e, |extensive.noise epochs run info e|

/-- A run whose noise stays within `slack` at every edge keeps its budget within the allowance. -/
theorem
  budget_le_allowance
    (extensive : Extensive I)
    (bound     : ℝ)
    (epochs    : ℕ)
    (run       : Trace I)
    (player    : P)
    {slack     : ℝ}
    (quiet     : ∀ info e, |extensive.noise epochs run info e| ≤ slack)
  :
    extensive.budget bound epochs run player ≤ allowance I bound epochs slack player
  :=
    by
    refine add_le_add le_rfl (Finset.sum_le_sum fun info _ => ?_)
    calc ∑ e, |extensive.noise epochs run info e|
      _ ≤ ∑ _ : Menu info, slack := Finset.sum_le_sum fun e _ => quiet info e
      _ = _ := by simp

/-- Along every run, no fixed deviation gains a player more than its budget. -/
theorem
  sum_gain_le_budget
    (extensive  : Extensive I)
    {sampler    : Sampler I}
    (comparator : Strategy I)
    (player     : P)
    {bound      : ℝ}
    (bounded    : extensive.game.Bounded bound)
    (samples    : extensive.Samples bound sampler)
    (epochs     : ℕ)
    {run        : Trace I}
    (drawn      : run ∈ (extensive.trace sampler epochs).support)
  :
    ∑ t ∈ Finset.range epochs, extensive.gain comparator player (run.played t) ≤
    extensive.budget bound epochs run player
  :=
    by
    have semipos   := (abs_nonneg _).trans (extensive.game.abs_value_le comparator player bounded)
    have trained   := extensive.memory_mem_support_learn sampler epochs drawn
    have contained := extensive.contained_learn samples epochs run.memory trained
    have stored    := extensive.stored_le comparator player semipos epochs run.memory contained
    have noisy     := Finset.sum_le_sum fun info (_ : info ∈ (myturn player : Finset I)) =>
      comparator.reach_mul_dotProduct_le (extensive.past info) info (extensive.noise epochs run info)
    have split     : ∀ info,
        Regret.cumRegret (fun t => run.played t info) (fun t => extensive.flow (run.played t) info) epochs =
        run.memory.regret info + extensive.noise epochs run info :=
      fun info => (add_sub_cancel _ _).symm
    rw [
      sum_gain_eq_sum_cumRegret,
      budget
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
    (extensive : Extensive I)
    {sampler   : Sampler I}
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (samples   : extensive.Samples bound sampler)
    (epochs    : ℕ)
    [NeZero epochs]
    {run       : Trace I}
    (drawn     : run ∈ (extensive.trace sampler epochs).support)
  :
    extensive.IsNash
      ((∑ player, extensive.budget bound epochs run player) / epochs)
      run.memory.average
  :=
    isNash_average_of_weighted heads zerosum (extensive.weighted_trace epochs drawn) (extensive.budget bound epochs run)
      fun comparator player => extensive.sum_gain_le_budget comparator player bounded samples epochs drawn

end Extensive
