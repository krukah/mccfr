import Mccfr.Regret.Current
namespace Regret

variable
  {E : Type*}
  [Fintype E]
  [Nonempty E]

/-- On nonnegative weights, regret matching only normalizes. -/
theorem
  current_density_mul_sum_of_nonneg
    (weights : Weights E)
    (semipos : 0 ≤ weights)
    (edge    : E)
  :
    (current weights).density edge * ∑ e, weights e = weights edge
  :=
    by
    classical
    have plain  := posPart_eq_self.mpr semipos
    have scaled := sum_posPart_mul_current_dotProduct (Pi.single edge 1) weights
    simp only [
      plain,
      dotProduct_single,
      mul_one
    ] at scaled
    rw [mul_comm]
    exact scaled

end Regret
