import Mccfr.Nonzero
import Mccfr.Measure.Denom
namespace Nonzero

variable
  {Edge : Type*}
  [CfrEdge Edge]

/-- A nonzero measure has positive total weight. -/
theorem
  denom_pos
    (measure : Nonzero Edge)
  :
    0 < measure.denom
  :=
    lt_of_le_of_ne measure.denom_nonneg (Ne.symm (mt measure.denom_eq_zero_iff.mp measure.nonzero))

end Nonzero
