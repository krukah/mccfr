import Mccfr.Extensive.Weighted.Average
import Mccfr.Extensive.Solve.Regret
import Mccfr.Form.Zerosum
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]

/-- No pair of deviations gains the two seats more than `epsilon` in total. -/
def
  IsNash
    (extensive : Extensive I)
    (epsilon   : ℝ)
    (strategy  : Strategy I)
  :
    Prop
  :=
    ∀ first second,
    extensive.gain first  0 strategy +
    extensive.gain second 1 strategy ≤
    epsilon

/-- If no deviation gains a seat more than its `limit` over the epochs, the weighted average is Nash up to
the limits over `epochs`. -/
theorem
  isNash_average_of_weighted
    {extensive  : Extensive I}
    {memory     : Memory I}
    {strategies : ℕ → Strategy I}
    {epochs     : ℕ}
    [NeZero epochs]
    (weighted   : extensive.Weighted memory strategies epochs)
    (limit      : Fin 2 → ℝ)
    (limited    : ∀ comparator seat,
      ∑ t ∈ Finset.range epochs, extensive.gain comparator seat (strategies t) ≤ limit seat)
  :
    extensive.IsNash ((limit 0 + limit 1) / epochs) memory.average
  :=
    by
    intro first second
    have zero := mul_value_average weighted first  0 1 (by decide)
    have one  := mul_value_average weighted second 1 0 (by decide)
    have keep := limited first  0
    have flip := limited second 1
    simp only [
      gain,
      Finset.sum_sub_distrib
    ] at keep flip
    have cancel  := Form.sum_value_one strategies extensive.game epochs
    have balance := Form.value_one memory.average extensive.game
    rw [
      gain,
      gain,
      le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos epochs))
    ]
    nlinarith

/-- Vanilla CFR converges: the average strategy is Nash up to the seats' regret bounds over `epochs`. -/
theorem
  isNash_average
    [Fintype I]
    [DecidableEq I]
    (extensive : Extensive I)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    extensive.IsNash
      ((∑ info ∈ (myturn 0 : Finset I), 2 * bound * √(Fintype.card (Menu info) * epochs) +
        ∑ info ∈ (myturn 1 : Finset I), 2 * bound * √(Fintype.card (Menu info) * epochs)) / epochs)
      (extensive.solve epochs).average
  :=
    by
    exact isNash_average_of_weighted (extensive.weighted_solve epochs)
      (fun seat => ∑ info ∈ (myturn seat : Finset I), 2 * bound * √(Fintype.card (Menu info) * epochs))
      (fun comparator seat => extensive.regret_le comparator seat bounded epochs)

end Extensive
