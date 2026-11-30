import Mccfr.Extensive.Decompose
import Mccfr.Extensive.Gain
import Mccfr.Extensive.Stored
namespace Extensive

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]
  [Fintype Info]
  [DecidableEq Info]

/-- The exact flow's credit is the deviation's gain. -/
theorem
  credit_flow
    (extensive  : Extensive Info)
    (comparator : Strategy Info)
    (seat       : Fin 2)
    (strategy   : Strategy Info)
  :
    extensive.credit comparator seat strategy (extensive.flow strategy) =
    extensive.gain   comparator seat strategy
  :=
    by
    rw [
      credit,
      gain,
      value_splice_sub
    ]

end Extensive
