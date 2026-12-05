import Mccfr.Simplex.Normalize
import Mccfr.Simplex.Uniform
import Mccfr.Regret.Gain
namespace Regret

variable
  {E : Type*}
  [Fintype E]
  [Nonempty E]

/-- Regret matching: play in proportion to positive regret, or uniformly when there is none. Rust:
`Profile::iterated_strategy`. -/
noncomputable def
  current
    (regret : Weights E)
  :
    Simplex E
  :=
    if nonzero : regret⁺ ≠ 0
    then Simplex.normalize regret⁺ ((posPart_nonneg regret).lt_of_ne (Ne.symm nonzero))
    else Simplex.uniform

/-- Scaling regret matching by total positive regret recovers the positive-regret sum. -/
theorem
  sum_posPart_mul_current_dotProduct
    (value  : Weights E)
    (regret : Weights E)
  :
    (∑ e, regret⁺ e) * ((current regret).density ⬝ᵥ value) =
    regret⁺ ⬝ᵥ value
  :=
    by
    rw [current]
    split_ifs with nonzero
    · exact Simplex.sum_mul_normalize_dotProduct value regret⁺ _
    · rw [not_not.mp nonzero]
      simp

/-- Regret matching gains nothing along positive regret. -/
theorem
  posPart_dotProduct_gain_current
    (regret   : Weights E)
    (cfactual : Weights E)
  :
    regret⁺ ⬝ᵥ gain (current regret) cfactual = 0
  :=
    by
    rw [
      dotProduct_gain,
      sub_eq_zero
    ]
    exact (sum_posPart_mul_current_dotProduct cfactual regret).symm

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
