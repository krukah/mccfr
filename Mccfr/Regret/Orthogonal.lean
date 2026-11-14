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
    (regret   : Utility Edge)
    (cfactual : Utility Edge)
  :
    regret⁺ ⬝ᵥ gain (iteratedStrategy regret) cfactual = 0
  :=
    by
    rw [dotProduct_gain]
    unfold iteratedStrategy
    split_ifs with positive
    · exact sub_eq_zero.mpr (Simplex.denom_mul_normalize (weights regret) positive cfactual).symm
    · rw [show regret⁺ = 0 from (weights regret).density_eq_zero_of_denom positive]
      simp

end Regret
