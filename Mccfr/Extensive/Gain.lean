import Mccfr.Extensive
import Mccfr.State.Spec.CfrGame.Value
import Mccfr.Strategy.Splice
namespace Extensive

variable
  {Info : Type*}
  {Edge : Type*}
  [CfrEdge Edge]
  [CfrInfo Info Edge]

/-- What `seat` gains by deviating from `strategy` to `comparator`. -/
noncomputable def
  gain
    (extensive  : Extensive Info)
    (comparator : Strategy Info)
    (seat       : Fin 2)
    (strategy   : Strategy Info)
  :
    ℝ
  :=
    extensive.game.value (comparator.splice strategy seat) seat -
    extensive.game.value                    strategy seat

end Extensive
