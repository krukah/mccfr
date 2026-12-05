import Mccfr.Extensive.Weighted.Average
import Mccfr.Extensive.Solve.Regret
import Mccfr.Form.Zerosum
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]

/-- No deviation per player gains the players more than `epsilon` in total. -/
def
  IsNash
    (extensive : Extensive I)
    (epsilon   : ℝ)
    (strategy  : Strategy I)
  :
    Prop
  :=
    ∀ comparators : Player → Strategy I,
    ∑ player, extensive.gain (comparators player) player strategy ≤ epsilon

/-- If no deviation gains a player more than its `limit` over the epochs, the weighted average is Nash up to
the limits over `epochs`. -/
theorem
  isNash_average_of_weighted
    {extensive  : Extensive I}
    {memory     : Memory I}
    {strategies : ℕ → Strategy I}
    {epochs     : ℕ}
    [NeZero epochs]
    (weighted   : extensive.Weighted memory strategies epochs)
    (limit      : Player → ℝ)
    (limited    : ∀ comparator player,
      ∑ t ∈ Finset.range epochs, extensive.gain comparator player (strategies t) ≤ limit player)
  :
    extensive.IsNash ((∑ player, limit player) / epochs) memory.average
  :=
    by
    intro comparators
    have zero := mul_value_average weighted (comparators 0) 0 1 (by decide)
    have one  := mul_value_average weighted (comparators 1) 1 0 (by decide)
    have keep := limited (comparators 0) 0
    have flip := limited (comparators 1) 1
    simp only [
      gain,
      Finset.sum_sub_distrib
    ] at keep flip
    have cancel  := Form.sum_value_one strategies extensive.game epochs
    have balance := Form.value_one memory.average extensive.game
    rw [
      Fin.sum_univ_two,
      Fin.sum_univ_two,
      gain,
      gain,
      le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos epochs))
    ]
    nlinarith

/-- Vanilla CFR converges: the average strategy is Nash up to the players' regret bounds over `epochs`. -/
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
      ((∑ player, ∑ info ∈ (myturn player : Finset I), 2 * bound * √(Fintype.card (Menu info) * epochs)) / epochs)
      (extensive.solve epochs).average
  :=
    isNash_average_of_weighted (extensive.weighted_solve epochs)
      (fun player => ∑ info ∈ (myturn player : Finset I), 2 * bound * √(Fintype.card (Menu info) * epochs))
      (fun comparator player => extensive.regret_le comparator player bounded epochs)

end Extensive
