import Mccfr.Extensive.Outcome
import Mccfr.Extensive.Trace.Azuma
import Mccfr.Extensive.Trace.Converge
import Mccfr.Extensive.Trace.Markov
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- A game bounded by `bound` is bounded by `bound / floor`, for a `floor` no more than one. -/
theorem
  bounded_div
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    {floor     : ℝ}
    (positive  : 0 < floor)
    (unit      : floor ≤ 1)
  :
    extensive.game.Bounded (bound / floor)
  :=
    Game.bounded_of_le
      (le_div_self (extensive.game.bound_nonneg (Fintype.card_pos_iff.mp (heads ▸ Nat.zero_lt_two)).some bounded)
        positive unit)
      _
      bounded

variable
  [Fintype I]
  [DecidableEq I]
  [DecidableEq E]

/-- MCCFR with outcome sampling converges to Nash in expectation, at external sampling's rate over `floor`: the
`1 / δ` of [Lanctot et al. 2009], Theorem 5, with `floor` the least chance the exploration has of any history
of a player. -/
theorem
  mean_exploit_outcome_le
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    {explore   : Strategy I → Strategy I}
    {floor     : ℝ}
    (positive  : 0 < floor)
    (unit      : floor ≤ 1)
    (explores  : ∀ strategy info a, floor ≤ (explore strategy).reach (⟨info, a⟩ :: extensive.past info))
    (epochs    : ℕ)
    [NeZero epochs]
  :
    (extensive.learn (extensive.outcome explore) epochs).mean (fun memory => extensive.exploit memory.average) ≤
    (∑ player, rate I bound epochs player) / epochs / floor
  :=
    (extensive.mean_exploit_le_of_samples heads zerosum
      (extensive.bounded_div heads bounded positive unit)
      (extensive.samples_outcome bounded positive unit explores)
      epochs).trans_eq (by simp only [rate_div, ← Finset.sum_div, div_right_comm])

/-- MCCFR with outcome sampling converges to Nash in probability, with the polynomial tail and the `1 / δ` of
[Lanctot et al. 2009], Theorem 5: the average strategy is exploitable by `epsilon` or more with probability at
most the expected bound over `epsilon`. -/
theorem
  prob_le_exploit_outcome_le
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    {explore   : Strategy I → Strategy I}
    {floor     : ℝ}
    (positive  : 0 < floor)
    (unit      : floor ≤ 1)
    (explores  : ∀ strategy info a, floor ≤ (explore strategy).reach (⟨info, a⟩ :: extensive.past info))
    (epochs    : ℕ)
    [NeZero epochs]
    {epsilon   : ℝ}
    (exceeds   : 0 < epsilon)
  :
    (extensive.learn (extensive.outcome explore) epochs).prob
      (fun memory => epsilon ≤ extensive.exploit memory.average) ≤
    (∑ player, rate I bound epochs player) / epochs / floor / epsilon
  :=
    (extensive.prob_le_exploit_le_of_samples heads zerosum
      (extensive.bounded_div heads bounded positive unit)
      (extensive.samples_outcome bounded positive unit explores)
      epochs exceeds).trans_eq (by simp only [rate_div, ← Finset.sum_div, div_right_comm _ (epochs : ℝ) floor])

/-- MCCFR with outcome sampling converges to Nash with high probability, with the Azuma–Hoeffding tail of
[Farina et al. 2020], Propositions 1 and 2, at the bound over `floor`. -/
theorem
  prob_lt_exploit_outcome_le
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    {explore   : Strategy I → Strategy I}
    {floor     : ℝ}
    (positive  : 0 < floor)
    (unit      : floor ≤ 1)
    (explores  : ∀ strategy info a, floor ≤ (explore strategy).reach (⟨info, a⟩ :: extensive.past info))
    (epochs    : ℕ)
    [NeZero epochs]
    {risk      : ℝ}
    (risky     : 0 < risk)
    (certain   : risk ≤ 1)
  :
    (extensive.learn (extensive.outcome explore) epochs).prob
      (fun memory =>
        (∑ player, confidence I (bound / floor) epochs risk player) / epochs < extensive.exploit memory.average) ≤
    risk
  :=
    extensive.prob_lt_exploit_le_of_samples heads zerosum
      (extensive.bounded_div heads bounded positive unit)
      (extensive.samples_outcome bounded positive unit explores)
      epochs risky certain

end Extensive
