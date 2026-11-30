import Mccfr.Measure.Denom
import Mccfr.Nonzero
namespace Nonzero

variable
  {Edge : Type*}
  [Fintype Edge]

/-- A nonzero measure has positive total weight. -/
theorem
  denom_pos
    (nonzero : Nonzero Edge)
  :
    0 < nonzero.denom
  :=
    by
    apply nonzero.denom_nonneg.lt_of_ne'
    exact mt nonzero.denom_eq_zero_iff.mp nonzero.nonzero

end Nonzero
