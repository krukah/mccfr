import Mccfr.Extensive.Trace.Budget
import Mccfr.Extensive.Trace.Rate.Summed
import Mccfr.Extensive.Exploit
namespace Extensive

variable
  [Info I E P]
  [Fintype I]
  {sampler : Sampler I}
  {bound   : ℝ}

/-- On average, a run's budget is at most its rate. -/
theorem
  mean_budget_le
    (extensive : Extensive I)
    (bounded   : extensive.game.Bounded bound)
    (estimates : extensive.Estimates bound sampler)
    (epochs    : ℕ)
    (player    : P)
  :
    (extensive.trace sampler epochs).mean (fun run => extensive.budget bound epochs run player) ≤
    rate I bound epochs player
  :=
    by
    simp only [
      budget,
      Simplex.mean_const_add,
      ← Finset.sum_fn,
      map_sum
    ]
    exact add_sum_le_allowance I bound epochs player fun info e =>
      extensive.mean_abs_noise_le bounded estimates info e epochs

/-- MCCFR under any sampler that estimates the counterfactual table converges to Nash in expectation: the average
strategy's expected exploitability shrinks like the root of the epochs over the epochs. -/
theorem
  mean_exploit_le_of_estimates
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (estimates : extensive.Estimates bound sampler)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    (extensive.mccfr sampler epochs).mean (fun memory => extensive.exploit memory.averageStrategy) ≤
    summedRate I bound epochs / epochs
  :=
    by
    rw [← mean_trace]
    refine (Simplex.mean_mono _ fun run drawn =>
      exploit_le_of_isNash
        (extensive.isNash_averageStrategy_trace heads zerosum bounded estimates epochs drawn)).trans ?_
    rw [
        summedRate,
        Simplex.mean_div,
      ← Finset.sum_fn,
      map_sum
    ]
    gcongr
    exact extensive.mean_budget_le bounded estimates epochs _

variable
  {epsilon : ℝ}

/-- MCCFR under any sampler that estimates the counterfactual table converges to Nash in probability: by Markov's
inequality, the average strategy is exploitable by `epsilon` or more with probability at most the expected bound over
`epsilon`. -/
theorem
  prob_le_exploit_le_of_estimates
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (estimates : extensive.Estimates bound sampler)
    (epochs    : ℕ)
    [NeZero epochs]
    (positive  : 0 < epsilon)
  :
    (extensive.mccfr sampler epochs).prob (fun memory => epsilon ≤ extensive.exploit memory.averageStrategy) ≤
    summedRate I bound epochs / epochs / epsilon
  :=
    (le_div_iff₀' positive).mpr
      (((extensive.mccfr sampler epochs).mul_prob_le_mean
        (fun memory => by
          simpa [totalDeviationGain] using
            extensive.isNash_exploit bounded memory.averageStrategy fun _ => memory.averageStrategy)
        epsilon).trans
        (extensive.mean_exploit_le_of_estimates heads zerosum bounded estimates epochs))

variable
  [DecidableEq E]

/-- MCCFR with external sampling [Lanctot et al. 2009] converges to Nash in expectation: the average strategy's
expected exploitability shrinks like the root of the epochs over the epochs. -/
theorem
  mean_exploit_le
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    (extensive.mccfrExternal epochs).mean (fun memory => extensive.exploit memory.averageStrategy) ≤
    summedRate I bound epochs / epochs
  :=
    extensive.mean_exploit_le_of_estimates heads zerosum bounded (extensive.estimates_externalSampling bounded) epochs

/-- MCCFR with external sampling converges to Nash in probability, with the polynomial tail of
[Lanctot et al. 2009], Theorem 4: by Markov's inequality, the average strategy is exploitable by `epsilon` or more
with probability at most the expected bound over `epsilon`. -/
theorem
  prob_le_exploit_le
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
    (positive  : 0 < epsilon)
  :
    (extensive.mccfrExternal epochs).prob (fun memory => epsilon ≤ extensive.exploit memory.averageStrategy) ≤
    summedRate I bound epochs / epochs / epsilon
  :=
    extensive.prob_le_exploit_le_of_estimates heads zerosum bounded (extensive.estimates_externalSampling bounded)
      epochs positive

end Extensive
