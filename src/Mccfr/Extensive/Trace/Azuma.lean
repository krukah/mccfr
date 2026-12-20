import Mccfr.Extensive.Trace.Budget
import Mccfr.Extensive.Trace.Confidence.Summed
import Mccfr.Extensive.Exploit
import Mccfr.Extensive.Trace.Rate
import Mccfr.Extensive.Trace.Tail
namespace Extensive

variable
  [Info I E P]
  [Fintype I]
  {sampler : Sampler I}
  {bound   : ℝ}

/-- A run whose noise stays within the deviation at every edge has an average exploitable within its confidence,
over the epochs. -/
theorem
  exploit_le_of_forall_abs_noise_le
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (estimates : extensive.Estimates bound sampler)
    (epochs    : ℕ)
    [NeZero epochs]
    (risk      : ℝ)
    {run       : Trace I}
    (drawn     : run ∈ (extensive.trace sampler epochs).support)
    (quiet     : ∀ choice : Choice I,
      |extensive.noise epochs run choice.1 choice.2| ≤ azumaDeviation I bound epochs risk)
  :
    extensive.exploit run.memory.averageStrategy ≤ summedConfidence I bound epochs risk / epochs
  :=
    (exploit_le_of_isNash (extensive.isNash_averageStrategy_trace heads zerosum bounded estimates epochs drawn)).trans
      (div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun player _ =>
          add_sum_le_allowance I bound epochs player fun info e => quiet ⟨info, e⟩)
        (Nat.cast_nonneg epochs))

variable
  {risk : ℝ}

/-- MCCFR under any sampler that estimates the counterfactual table converges to Nash with high probability: except with
probability `risk`, the average strategy's exploitability is within Blackwell's bound plus a deviation growing
like `√(epochs log (1 / risk))`, over the epochs. -/
theorem
  prob_lt_exploit_le_of_estimates
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (estimates : extensive.Estimates bound sampler)
    (epochs    : ℕ)
    [NeZero epochs]
    (risky     : 0 < risk)
    (unit      : risk ≤ 1)
  :
    (extensive.mccfr sampler epochs).prob
      (fun memory => summedConfidence I bound epochs risk / epochs < extensive.exploit memory.averageStrategy) ≤
    risk
  :=
    by
    obtain ⟨player⟩        := Fintype.card_pos_iff.mp (heads ▸ Nat.zero_lt_two)
    have semipos           := extensive.game.bound_nonneg player bounded
    obtain flat | positive := semipos.eq_or_lt
    · refine ((extensive.mccfr sampler epochs).prob_nonpos fun memory _ => not_lt.mpr ?_).trans risky.le
      have capped : extensive.exploit memory.averageStrategy ≤ 0 := by
        simpa [← flat] using extensive.exploit_le bounded memory.averageStrategy
      exact capped.trans (div_nonneg
        (Finset.sum_nonneg fun player _ =>
          allowance_nonneg I semipos epochs (azumaDeviation_nonneg I semipos epochs risk) player)
        (Nat.cast_nonneg epochs))
    · rw [← prob_trace]
      refine ((extensive.trace sampler epochs).prob_mono fun run drawn exceeds => ?_).trans
        (extensive.prob_lt_abs_noise_le bounded estimates positive epochs risky unit)
      exact (not_forall.mp fun quiet => not_le.mpr exceeds
        (extensive.exploit_le_of_forall_abs_noise_le heads zerosum bounded estimates epochs risk drawn quiet)).imp
        fun _ => not_le.mp

variable
  [DecidableEq E]

/-- MCCFR with external sampling converges to Nash with high probability, with the Azuma–Hoeffding tail of
[Farina et al. 2020], Propositions 1 and 2: except with probability `risk`, the average strategy's exploitability
is within Blackwell's bound plus a deviation growing like `√(epochs log (1 / risk))`, over the epochs. -/
theorem
  prob_lt_exploit_le
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
    (risky     : 0 < risk)
    (unit      : risk ≤ 1)
  :
    (extensive.mccfrExternal epochs).prob
      (fun memory => summedConfidence I bound epochs risk / epochs < extensive.exploit memory.averageStrategy) ≤
    risk
  :=
    extensive.prob_lt_exploit_le_of_estimates heads zerosum bounded (extensive.estimates_externalSampling bounded)
      epochs risky unit

end Extensive
