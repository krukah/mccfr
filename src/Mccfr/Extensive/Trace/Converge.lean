import Mccfr.Extensive.Trace.Budget
import Mccfr.Extensive.Trace.Rate.ExpectedBound
import Mccfr.Extensive.Exploit
import Mccfr.Extensive.Coarse
import Mccfr.Simplex.Prob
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
      budget,
      Simplex.mean_const_add,
      ← Finset.sum_fn,
      map_sum
    ]
    exact add_sum_le_allowance I bound epochs player fun info e =>
      extensive.mean_abs_noise_le bounded samples info e epochs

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
    expectedBound I bound epochs / epochs
  :=
    by
    rw [← mean_trace]
    refine (Simplex.mean_mono _ fun run drawn =>
      exploit_le_of_isNash (extensive.isNash_average_trace heads zerosum bounded samples epochs drawn)).trans ?_
    rw [
        expectedBound,
        Simplex.mean_div,
      ← Finset.sum_fn,
      map_sum
    ]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun player _ => extensive.mean_budget_le bounded samples epochs player)
      (Nat.cast_nonneg epochs)

/-- MCCFR under any sampler that estimates the flow converges to Nash in probability: by Markov's inequality, the
average strategy is exploitable by `epsilon` or more with probability at most the expected bound over `epsilon`. -/
theorem
  prob_le_exploit_le_of_samples
    {bound     : ℝ}
    {epsilon   : ℝ}
    {sampler   : Sampler I}
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (samples   : extensive.Samples bound sampler)
    (epochs    : ℕ)
    [NeZero epochs]
    (positive  : 0 < epsilon)
  :
    (extensive.learn sampler epochs).prob (fun memory => epsilon ≤ extensive.exploit memory.average) ≤
    expectedBound I bound epochs / epochs / epsilon
  :=
    by
    have markov := (extensive.learn sampler epochs).mul_prob_le_mean
      (fun memory => extensive.exploit_nonneg bounded memory.average)
      epsilon
    rw [
      le_div_iff₀ positive,
      mul_comm
    ]
    exact markov.trans (extensive.mean_exploit_le_of_samples heads zerosum bounded samples epochs)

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
    expectedBound I bound epochs / epochs
  :=
    extensive.mean_exploit_le_of_samples heads zerosum bounded (extensive.samples_sample bounded) epochs

/-- MCCFR with external sampling converges to Nash in probability, with the polynomial tail of
[Lanctot et al. 2009], Theorem 4: by Markov's inequality, the average strategy is exploitable by `epsilon` or more
with probability at most the expected bound over `epsilon`. -/
theorem
  prob_le_exploit_le
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
    {epsilon   : ℝ}
    (positive  : 0 < epsilon)
  :
    (extensive.train epochs).prob (fun memory => epsilon ≤ extensive.exploit memory.average) ≤
    expectedBound I bound epochs / epochs / epsilon
  :=
    extensive.prob_le_exploit_le_of_samples heads zerosum bounded (extensive.samples_sample bounded) epochs positive

/-- MCCFR with external sampling among any finite number of players, zero-sum or not: draw a run, then one of its
epochs; the strategy played is a coarse correlated equilibrium up to the largest player's rate over `epochs`. -/
theorem
  isCoarse_trace
    (extensive : Extensive I)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    extensive.IsCoarse
      ((⨆ player, rate I bound epochs player) / epochs)
      ((extensive.trace extensive.sample epochs).bind fun run => Simplex.empirical run.played epochs)
  :=
    by
    intro comparator player
    have samples := extensive.samples_sample bounded
    rw [Simplex.mean_bind]
    simp only [Simplex.mean_empirical]
    refine (Simplex.mean_mono _ fun run drawn => div_le_div_of_nonneg_right
      (extensive.sum_gain_le_budget comparator player bounded samples epochs drawn)
      (Nat.cast_nonneg epochs)).trans ?_
    rw [Simplex.mean_div]
    exact div_le_div_of_nonneg_right
      ((extensive.mean_budget_le bounded samples epochs player).trans
       (le_ciSup (Set.finite_range (rate I bound epochs)).bddAbove player))
      (Nat.cast_nonneg epochs)

end Extensive
