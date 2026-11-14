import Mccfr.Regret.Gain
import Mccfr.Regret.IteratedStrategy
namespace Regret

variable
  {Edge : Type*}
  [CfrEdge Edge]
  [Nonempty Edge]

/-- Regret matching gains nothing along positive regret. -/
theorem
  iteratedStrategy_orthogonal
    (regret   : Weights Edge)
    (cfactual : Weights Edge)
  :
    regret⁺ ⬝ᵥ gain (iteratedStrategy regret) cfactual = 0
  :=
    by
    rw [
      dotProduct_gain,
      sub_eq_zero
    ]
    exact (denom_mul_iteratedStrategy cfactual regret).symm

end Regret
