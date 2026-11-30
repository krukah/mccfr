import Mccfr.Regret.Current
namespace Regret

variable
  {Edge : Type*}
  [Fintype Edge]
  [Nonempty Edge]

/-- On nonnegative weights, regret matching only normalizes. -/
theorem
  density_mul_sum
    (weights : Weights Edge)
    (semipos : ∀ e, 0 ≤ weights e)
    (edge    : Edge)
  :
    (current weights).density edge * ∑ e, weights e = weights edge
  :=
    by
    classical
    have plain  : weights⁺ = weights := funext fun e => posPart_eq_self.mpr (semipos e)
    have scaled := denom_mul_current (Pi.single edge 1) weights
    simp only [
      plain,
      dotProduct_single,
      mul_one
    ] at scaled
    rw [mul_comm]
    exact scaled

end Regret
