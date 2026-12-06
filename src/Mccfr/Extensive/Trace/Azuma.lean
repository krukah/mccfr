import Mccfr.Extensive.Trace.Budget
import Mccfr.Extensive.Trace.Confidence
import Mccfr.Extensive.Weighted.Exploit
import Mccfr.Extensive.Trace.Tail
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

/-- A run whose noise stays within the deviation at every edge has an average exploitable within its confidence,
over the epochs. -/
theorem
  exploit_le_of_forall_abs_noise_le
    (extensive : Extensive I)
    {sampler   : Sampler I}
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (samples   : extensive.Samples bound sampler)
    (epochs    : ℕ)
    [NeZero epochs]
    (risk      : ℝ)
    {run       : Trace I}
    (drawn     : run ∈ (extensive.trace sampler epochs).support)
    (quiet     : ∀ choice : Choice I,
      |extensive.noise epochs run choice.1 choice.2| ≤
      4 * bound * √(2 * epochs * Real.log (2 * Fintype.card (Choice I) / risk)))
  :
    extensive.exploit run.memory.average ≤ (∑ player, confidence I bound epochs risk player) / epochs
  :=
    (exploit_le_of_isNash (extensive.isNash_trace heads zerosum bounded samples epochs drawn)).trans
      (div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun player _ =>
          extensive.budget_le_allowance bound epochs run player fun info e => quiet ⟨info, e⟩)
        (Nat.cast_nonneg epochs))

/-- With a positive bound, the average is exploitable beyond its confidence only if some edge's noise exceeds its
deviation, and Azuma–Hoeffding makes that improbable. -/
theorem
  prob_lt_exploit_le_of_pos
    (extensive : Extensive I)
    {sampler   : Sampler I}
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (samples   : extensive.Samples bound sampler)
    (positive  : 0 < bound)
    (epochs    : ℕ)
    [NeZero epochs]
    {risk      : ℝ}
    (risky     : 0 < risk)
    (unit      : risk ≤ 1)
  :
    (extensive.learn sampler epochs).prob
      (fun memory => (∑ player, confidence I bound epochs risk player) / epochs < extensive.exploit memory.average) ≤
    risk
  :=
    by
    rw [← prob_trace]
    refine ((extensive.trace sampler epochs).prob_mono fun run drawn exceeds => ?_).trans
      (extensive.prob_lt_abs_noise_le bounded samples positive epochs risky unit)
    by_cases quiet : ∀ choice : Choice I,
        |extensive.noise epochs run choice.1 choice.2| ≤
        4 * bound * √(2 * epochs * Real.log (2 * Fintype.card (Choice I) / risk))
    · exact absurd
        (extensive.exploit_le_of_forall_abs_noise_le heads zerosum bounded samples epochs risk drawn quiet)
        (not_le.mpr exceeds)
    · obtain ⟨choice, loud⟩ := not_forall.mp quiet
      exact ⟨choice, not_le.mp loud⟩

/-- MCCFR under any sampler that estimates the flow converges to Nash with high probability: except with
probability `risk`, the average strategy's exploitability is within Blackwell's bound plus a deviation growing
like `√(epochs log (1 / risk))`, over the epochs. -/
theorem
  prob_lt_exploit_le_of_samples
    (extensive : Extensive I)
    {sampler   : Sampler I}
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (samples   : extensive.Samples bound sampler)
    (epochs    : ℕ)
    [NeZero epochs]
    {risk      : ℝ}
    (risky     : 0 < risk)
    (unit      : risk ≤ 1)
  :
    (extensive.learn sampler epochs).prob
      (fun memory => (∑ player, confidence I bound epochs risk player) / epochs < extensive.exploit memory.average) ≤
    risk
  :=
    by
    obtain ⟨player⟩        := Fintype.card_pos_iff.mp (heads ▸ Nat.zero_lt_two)
    have semipos           := (abs_nonneg _).trans (extensive.game.abs_value_le Strategy.uniform player bounded)
    obtain flat | positive := semipos.eq_or_lt
    · refine ((extensive.learn sampler epochs).prob_nonpos fun memory _ => not_lt.mpr ?_).trans risky.le
      have capped : extensive.exploit memory.average ≤ 0 := by
        simpa [← flat] using extensive.exploit_le bounded memory.average
      exact capped.trans (div_nonneg
        (Finset.sum_nonneg fun player _ =>
          allowance_nonneg I semipos epochs (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) player)
        (Nat.cast_nonneg epochs))
    · exact extensive.prob_lt_exploit_le_of_pos heads zerosum bounded samples positive epochs risky unit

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
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
    {risk      : ℝ}
    (risky     : 0 < risk)
    (unit      : risk ≤ 1)
  :
    (extensive.train epochs).prob
      (fun memory => (∑ player, confidence I bound epochs risk player) / epochs < extensive.exploit memory.average) ≤
    risk
  :=
    extensive.prob_lt_exploit_le_of_samples heads zerosum bounded (extensive.samples_sample bounded) epochs risky unit

end Extensive
