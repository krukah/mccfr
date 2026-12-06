import Mccfr.Extensive
import Mccfr.Game.Value
import Mccfr.Strategy.Splice
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- What `player` gains by deviating from `strategy` to `comparator`. -/
noncomputable def
  gain
    (extensive  : Extensive I)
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
  gain_self
    (extensive : Extensive I)
    (player    : P)
    (strategy  : Strategy I)
  :
    extensive.gain strategy player strategy = 0
  :=
    by
    simp [gain]

/-- What one deviation per player gains the players in total. -/
noncomputable abbrev
  gains
    (extensive   : Extensive I)
    (comparators : P → Strategy I)
    (strategy    : Strategy I)
  :
    ℝ
  :=
    ∑ player, extensive.gain (comparators player) player strategy

end Extensive
