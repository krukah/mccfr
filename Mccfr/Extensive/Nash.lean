import Mccfr.Extensive.Average
import Mccfr.Extensive.Regret
import Mccfr.State.Spec.CfrGame.Zerosum
namespace Extensive

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]

/-- No pair of deviations gains the two seats more than `epsilon` in total. -/
def
  IsNash
    (extensive : Extensive Info)
    (epsilon   : ℝ)
    (strategy  : Strategy Info)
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
    {extensive  : Extensive Info}
    {memory     : Memory Info}
    {strategies : ℕ → Strategy Info}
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
    have cancel  := CfrGame.sum_value_one strategies extensive.game epochs
    have balance := CfrGame.value_one memory.average extensive.game
    rw [
      gain,
      gain,
      le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos epochs))
    ]
    nlinarith

/-- Vanilla CFR converges: the average strategy is Nash up to the seats' regret bounds over `epochs`. -/
theorem
  isNash_average
    [Fintype Info]
    [DecidableEq Info]
    (extensive : Extensive Info)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    extensive.IsNash
      ((∑ info ∈ (owned 0 : Finset Info), 2 * bound * √(Fintype.card (Menu info) * epochs) +
        ∑ info ∈ (owned 1 : Finset Info), 2 * bound * √(Fintype.card (Menu info) * epochs)) / epochs)
      (extensive.solve epochs).average
  :=
    by
    exact isNash_average_of_weighted (extensive.weighted_solve epochs)
      (fun seat => ∑ info ∈ (owned seat : Finset Info), 2 * bound * √(Fintype.card (Menu info) * epochs))
      (fun comparator seat => extensive.regret_le comparator seat bounded epochs)

end Extensive
