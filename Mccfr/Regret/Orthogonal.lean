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
    rw [dotProduct_gain]
    unfold iteratedStrategy
    split_ifs with positive
    · exact sub_eq_zero.mpr (Simplex.denom_mul_normalize cfactual (measure regret) positive).symm
    · have zero := le_antisymm (not_lt.mp positive) (measure regret).denom_nonneg
      rw [show regret⁺ = 0 from (measure regret).denom_eq_zero_iff.mp zero]
      simp

end Regret
