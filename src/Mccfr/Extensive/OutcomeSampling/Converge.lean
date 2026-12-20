import Mccfr.Extensive.OutcomeSampling
import Mccfr.Extensive.Trace.Azuma
import Mccfr.Extensive.Trace.Converge
namespace Extensive

variable
  [Info I E P]
  {bound : ℝ}
  {floor : ℝ}

/-- A game bounded by `bound` is bounded by `bound / floor`, for a `floor` no more than one. -/
theorem
  bounded_div
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (bounded   : extensive.game.Bounded bound)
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
  [DecidableEq E]
  (extensive : Extensive I)
  {explore   : Strategy I → Strategy I}

/-- MCCFR with outcome sampling converges to Nash in expectation, at external sampling's rate over `floor`: the
`1 / δ` of [Lanctot et al. 2009], Theorem 5, with `floor` the least chance the exploration has of any history
of a player. -/
theorem
  mean_exploit_outcomeSampling_le
    (heads    : HeadsUp P)
    (zerosum  : extensive.game.Zerosum)
    (bounded  : extensive.game.Bounded bound)
    (positive : 0 < floor)
    (unit     : floor ≤ 1)
    (explores : ∀ strategy info a, floor ≤ (explore strategy).reach (⟨info, a⟩ :: extensive.past info))
    (epochs   : ℕ)
    [NeZero epochs]
  :
    (extensive.mccfr (extensive.outcomeSampling explore) epochs).mean
      (fun memory => extensive.exploit memory.averageStrategy) ≤
    summedRate I bound epochs / epochs / floor
  :=
    (extensive.mean_exploit_le_of_estimates heads zerosum
      (extensive.bounded_div heads bounded positive unit)
      (extensive.estimates_outcomeSampling bounded positive unit explores)
      epochs).trans_eq (by rw [summedRate_div, div_right_comm _ (epochs : ℝ) floor])

/-- MCCFR with outcome sampling converges to Nash with high probability, with the Azuma–Hoeffding tail of
[Farina et al. 2020], Propositions 1 and 2, at the bound over `floor`. -/
theorem
  prob_lt_exploit_outcomeSampling_le
    (heads    : HeadsUp P)
    (zerosum  : extensive.game.Zerosum)
    (bounded  : extensive.game.Bounded bound)
    (positive : 0 < floor)
    (unit     : floor ≤ 1)
    (explores : ∀ strategy info a, floor ≤ (explore strategy).reach (⟨info, a⟩ :: extensive.past info))
    (epochs   : ℕ)
    [NeZero epochs]
    {risk     : ℝ}
    (risky    : 0 < risk)
    (certain  : risk ≤ 1)
  :
    (extensive.mccfr (extensive.outcomeSampling explore) epochs).prob
      (fun memory =>
        summedConfidence I (bound / floor) epochs risk / epochs < extensive.exploit memory.averageStrategy) ≤
    risk
  :=
    extensive.prob_lt_exploit_le_of_estimates heads zerosum
      (extensive.bounded_div heads bounded positive unit)
      (extensive.estimates_outcomeSampling bounded positive unit explores)
      epochs risky certain

end Extensive
