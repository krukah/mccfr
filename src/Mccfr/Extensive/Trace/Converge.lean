import Mccfr.Extensive.Trace.Budget
import Mccfr.Extensive.Trace.Rate
import Mccfr.Extensive.Weighted.Exploit
import Mccfr.Extensive.Trace.Variance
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

/-- On average, a run's budget is at most its rate. -/
theorem
  mean_budget_le
    (extensive : Extensive I)
    {sampler   : Sampler I}
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (samples   : extensive.Samples bound sampler)
    (epochs    : ℕ)
    (player    : P)
  :
    (extensive.trace sampler epochs).mean (fun run => extensive.budget bound epochs run player) ≤
    rate I bound epochs player
  :=
    by
    simp only [
      rate,
      allowance,
      budget,
      Simplex.mean_const_add,
      ← Finset.sum_fn,
      map_sum
    ]
    refine add_le_add le_rfl (Finset.sum_le_sum fun info _ => ?_)
    calc ∑ e, (extensive.trace sampler epochs).mean (fun run => |extensive.noise epochs run info e|)
      _ ≤ ∑ _ : Menu info, 4 * bound * √epochs :=
        Finset.sum_le_sum fun e _ => extensive.mean_abs_noise_le bounded samples info e epochs
      _ = Fintype.card (Menu info) * (4 * bound * √epochs) := by simp

/-- MCCFR under any sampler that estimates the flow converges to Nash in expectation: the average strategy's
expected exploitability shrinks like the root of the epochs over the epochs. -/
theorem
  mean_exploit_le_of_samples
    (extensive : Extensive I)
    {sampler   : Sampler I}
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (samples   : extensive.Samples bound sampler)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    (extensive.learn sampler epochs).mean (fun memory => extensive.exploit memory.average) ≤
    (∑ player, rate I bound epochs player) / epochs
  :=
    by
    rw [← mean_trace]
    calc (extensive.trace sampler epochs).mean (fun run => extensive.exploit run.memory.average)
      _ ≤ (extensive.trace sampler epochs).mean
            (fun run => (∑ player, extensive.budget bound epochs run player) / epochs) :=
        Simplex.mean_mono _ fun run drawn =>
          exploit_le_of_isNash (extensive.isNash_trace heads zerosum bounded samples epochs drawn)
      _ = (∑ player, (extensive.trace sampler epochs).mean
            (fun run => extensive.budget bound epochs run player)) / epochs := by
        rw [
          Simplex.mean_div,
          ← Finset.sum_fn,
          map_sum
        ]
      _ ≤ _ :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun player _ => extensive.mean_budget_le bounded samples epochs player)
          (Nat.cast_nonneg epochs)

variable
  [DecidableEq E]

/-- MCCFR with external sampling [Lanctot et al. 2009] converges to Nash in expectation: the average strategy's
expected exploitability shrinks like the root of the epochs over the epochs. -/
theorem
  mean_exploit_le
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    (extensive.train epochs).mean (fun memory => extensive.exploit memory.average) ≤
    (∑ player, rate I bound epochs player) / epochs
  :=
    extensive.mean_exploit_le_of_samples heads zerosum bounded (extensive.samples_sample bounded) epochs

end Extensive
