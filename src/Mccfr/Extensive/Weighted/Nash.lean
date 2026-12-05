import Mccfr.Extensive.Weighted.Average
import Mccfr.Extensive.Solve.Regret
import Mccfr.Form.Zerosum
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- No deviation per player gains the players more than `epsilon` in total. -/
def
  IsNash
    (extensive : Extensive I)
    (epsilon   : ℝ)
    (strategy  : Strategy I)
  :
    Prop
  :=
    ∀ comparators : P → Strategy I,
    ∑ player, extensive.gain (comparators player) player strategy ≤ epsilon

/-- Against one comparator, a player's gain over the epochs is its limit plus the value it lost to the average. -/
theorem
  mul_gain_average_le
    {extensive  : Extensive I}
    {memory     : Memory I}
    {strategies : ℕ → Strategy I}
    {epochs     : ℕ}
    (heads      : HeadsUp P)
    (weighted   : extensive.Weighted memory strategies epochs)
    (limit      : P → ℝ)
    (limited    : ∀ comparator player,
      ∑ t ∈ Finset.range epochs, extensive.gain comparator player (strategies t) ≤ limit player)
    (comparator : Strategy I)
    (player     : P)
  :
    epochs * extensive.gain comparator player memory.average ≤
    limit player +
    ∑ t ∈ Finset.range epochs, extensive.game.value (strategies t) player -
    epochs * extensive.game.value memory.average player
  :=
    by
    obtain ⟨other, distinct⟩ := heads.exists_ne player
    have deviated := mul_value_average heads weighted comparator player other distinct
    have bounded  := limited comparator player
    simp only [
      gain,
      Finset.sum_sub_distrib
    ] at bounded
    rw [
      gain,
      mul_sub,
      deviated
    ]
    linarith

/-- If no deviation gains a player more than its `limit` over the epochs, the weighted average is Nash up to
the limits over `epochs`. -/
theorem
  isNash_average_of_weighted
    {extensive  : Extensive I}
    {memory     : Memory I}
    {strategies : ℕ → Strategy I}
    {epochs     : ℕ}
    [NeZero epochs]
    (heads      : HeadsUp P)
    (zerosum    : extensive.game.Zerosum)
    (weighted   : extensive.Weighted memory strategies epochs)
    (limit      : P → ℝ)
    (limited    : ∀ comparator player,
      ∑ t ∈ Finset.range epochs, extensive.gain comparator player (strategies t) ≤ limit player)
  :
    extensive.IsNash ((∑ player, limit player) / epochs) memory.average
  :=
    by
    intro comparators
    have each    := fun player =>
      mul_gain_average_le heads weighted limit limited (comparators player) player
    have cancel  : ∑ player, ∑ t ∈ Finset.range epochs, extensive.game.value (strategies t) player = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun t _ => Form.sum_value_eq_zero (strategies t) extensive.game zerosum
    have balance := Form.sum_value_eq_zero memory.average extensive.game zerosum
    have total   := Finset.sum_le_sum fun player (_ : player ∈ Finset.univ) => each player
    rw [
      ← Finset.mul_sum,
        Finset.sum_sub_distrib,
        Finset.sum_add_distrib,
      ← Finset.mul_sum,
        cancel,
        balance
    ] at total
    rw [le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos epochs))]
    linarith

/-- Vanilla CFR converges: the average strategy is Nash up to the players' regret bounds over `epochs`. -/
theorem
  isNash_average
    [Fintype I]
    [DecidableEq I]
    (extensive : Extensive I)
    {bound     : ℝ}
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    extensive.IsNash
      ((∑ player, ∑ info ∈ (myturn player : Finset I), 2 * bound * √(Fintype.card (Menu info) * epochs)) / epochs)
      (extensive.solve epochs).average
  :=
    isNash_average_of_weighted heads zerosum (extensive.weighted_solve epochs)
      (fun player => ∑ info ∈ (myturn player : Finset I), 2 * bound * √(Fintype.card (Menu info) * epochs))
      (fun comparator player => extensive.regret_le comparator player bounded epochs)

end Extensive
