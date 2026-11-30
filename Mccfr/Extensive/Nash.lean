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
  Nash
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
  nash_weighted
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
    extensive.Nash ((limit 0 + limit 1) / epochs) memory.average
  :=
    by
    intro first second
    have zero := mul_value_average weighted first  0 1 (by decide)
    have one  := mul_value_average weighted second 1 0 (by decide)
    have keep := limited first  0
    have flip := limited second 1
    simp only [gain, Finset.sum_sub_distrib] at keep flip
    have cancel :
         ∑ t ∈ Finset.range epochs, extensive.game.value (strategies t) 1 =
        -∑ t ∈ Finset.range epochs, extensive.game.value (strategies t) 0 := by
      simp [CfrGame.value_one, Finset.sum_neg_distrib]
    have balance := CfrGame.value_one memory.average extensive.game
    have positive : (0 : ℝ) < epochs := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne epochs)
    rw [gain, gain, le_div_iff₀ positive]
    nlinarith

/-- Vanilla CFR converges: the average strategy is Nash up to the seats' regret bounds over `epochs`. -/
theorem
  nash_average
    [Fintype Info]
    [DecidableEq Info]
    (extensive : Extensive Info)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    extensive.Nash
      ((∑ info ∈ (owned 0 : Finset Info), 2 * bound * √(Fintype.card (Menu info) * epochs) +
        ∑ info ∈ (owned 1 : Finset Info), 2 * bound * √(Fintype.card (Menu info) * epochs)) / epochs)
      (extensive.solve epochs).average
  :=
    by
    exact nash_weighted (extensive.weighted_solve epochs)
      (fun seat => ∑ info ∈ (owned seat : Finset Info), 2 * bound * √(Fintype.card (Menu info) * epochs))
      (fun comparator seat => extensive.regret_le comparator seat bounded epochs)

end Extensive
