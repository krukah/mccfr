import Mccfr.Extensive.Average
import Mccfr.Extensive.Regret
import Mccfr.State.Spec.CfrGame.Zerosum
namespace Extensive

variable
  {Info : Type*}
  {Edge : Type*}
  [CfrEdge Edge]
  [CfrInfo Info Edge]
  [Fintype Info]
  [DecidableEq Info]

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
    extensive.gain first 0 strategy +
    extensive.gain second 1 strategy ≤
    epsilon

/-- Against the average, a deviation's value is at most the epochs' values plus the regret bound. -/
theorem
  mul_value_average_le
    (extensive  : Extensive Info)
    (comparator : Strategy Info)
    (seat       : Fin 2)
    (other      : Fin 2)
    (distinct   : other ≠ seat)
    {bound      : ℝ}
    (bounded    : extensive.game.Bounded bound)
    (epochs     : ℕ)
  :
    epochs * extensive.game.value (comparator.splice (extensive.solve epochs).average seat) seat ≤
    ∑ info ∈ (owned seat : Finset Info), 2 * bound * √(Fintype.card (Menu info) * epochs) +
    ∑ t ∈ Finset.range epochs, extensive.game.value (extensive.current t) seat
  :=
    by
    have limited := extensive.regret_le comparator seat bounded epochs
    simp only [Extensive.regret, gain, Finset.sum_sub_distrib] at limited
    rw [mul_value_average extensive comparator seat other distinct epochs]
    linarith

/-- Vanilla CFR converges: the average strategy is Nash up to the seats' regret bounds over `epochs`. -/
theorem
  nash_average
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
    intro first second
    have zero := extensive.mul_value_average_le first 0 1 (by decide) bounded epochs
    have one := extensive.mul_value_average_le second 1 0 (by decide) bounded epochs
    have cancel : ∑ t ∈ Finset.range epochs, extensive.game.value (extensive.current t) 1 =
        -∑ t ∈ Finset.range epochs, extensive.game.value (extensive.current t) 0 := by
      simp [CfrGame.value_one, Finset.sum_neg_distrib]
    have balance := CfrGame.value_one (extensive.solve epochs).average extensive.game
    have positive : (0 : ℝ) < epochs := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne epochs)
    rw [gain, gain, le_div_iff₀ positive]
    nlinarith

end Extensive
