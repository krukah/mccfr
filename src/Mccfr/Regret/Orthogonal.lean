import Mccfr.Regret.Current
import Mccfr.Regret.Gain
namespace Regret

variable
  {E : Type*}
  [Fintype E]
  [Nonempty E]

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

end Regret
