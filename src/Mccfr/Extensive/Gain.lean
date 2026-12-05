import Mccfr.Extensive
import Mccfr.Form.Value
import Mccfr.Strategy.Splice
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]

/-- What `player` gains by deviating from `strategy` to `comparator`. -/
noncomputable def
  gain
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (player     : Player)
    (strategy   : Strategy I)
  :
    ℝ
  :=
    extensive.game.value (comparator.splice strategy player) player -
    extensive.game.value                    strategy player

end Extensive
