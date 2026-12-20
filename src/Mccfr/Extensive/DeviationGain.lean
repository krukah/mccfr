import Mccfr.Extensive
import Mccfr.Game.Value
import Mccfr.Strategy.Splice
namespace Extensive

variable
  [Info I E P]
  (extensive : Extensive I)

/-- What `player` gains by deviating from `strategy` to `comparator`. -/
noncomputable def
  deviationGain
    (comparator : Strategy I)
    (player     : P)
    (strategy   : Strategy I)
  :
    ℝ
  :=
    extensive.game.value (comparator.splice strategy player) player -
    extensive.game.value                    strategy player

/-- Deviating to the strategy already played gains nothing. -/
@[simp]
theorem
  deviationGain_self
    (player   : P)
    (strategy : Strategy I)
  :
    extensive.deviationGain strategy player strategy = 0
  :=
    by
    simp [deviationGain]

/-- What one deviation per player gains the players in total. -/
noncomputable abbrev
  totalDeviationGain
    (comparators : P → Strategy I)
    (strategy    : Strategy I)
  :
    ℝ
  :=
    ∑ player, extensive.deviationGain (comparators player) player strategy

end Extensive
