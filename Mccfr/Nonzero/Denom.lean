import Mccfr.Nonzero
import Mccfr.Measure.Denom
namespace Nonzero

variable
  {Edge : Type*}
  [CfrEdge Edge]

/-- A nonzero measure has positive total weight. -/
theorem
  denom_pos
    (nonzero : Nonzero Edge)
  :
    0 < nonzero.denom
  :=
    lt_of_le_of_ne nonzero.denom_nonneg (Ne.symm (mt nonzero.denom_eq_zero_iff.mp nonzero.nonzero))

end Nonzero
