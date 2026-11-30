import Mccfr.Regret.Current
import Mccfr.Regret.Gain
namespace Regret

variable
  {Edge : Type*}
  [Fintype Edge]
  [Nonempty Edge]

/-- Regret matching gains nothing along positive regret. -/
theorem
  current_orthogonal
    (regret   : Weights Edge)
    (cfactual : Weights Edge)
  :
    regret⁺ ⬝ᵥ gain (current regret) cfactual = 0
  :=
    by
    rw [
      dotProduct_gain,
      sub_eq_zero
    ]
    exact (denom_mul_current cfactual regret).symm

end Regret
