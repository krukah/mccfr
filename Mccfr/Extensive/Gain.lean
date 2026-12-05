import Mccfr.Extensive
import Mccfr.State.Spec.Form.Value
import Mccfr.Strategy.Splice
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]

/-- What `seat` gains by deviating from `strategy` to `comparator`. -/
noncomputable def
  gain
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (seat       : Fin 2)
    (strategy   : Strategy I)
  :
    ℝ
  :=
    extensive.game.value (comparator.splice strategy seat) seat -
    extensive.game.value                    strategy seat

end Extensive
