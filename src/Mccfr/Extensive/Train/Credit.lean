import Mccfr.Extensive.Decompose
import Mccfr.Extensive.Gain
import Mccfr.Extensive.Train.Stored
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]
  [Fintype I]
  [DecidableEq I]

/-- The exact flow's credit is the deviation's gain. -/
theorem
  credit_flow
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (seat       : Fin 2)
    (strategy   : Strategy I)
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
