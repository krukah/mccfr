import Mccfr.Strategy.Splice
namespace Strategy

variable
  [Info I E P]

/-- `solved` at the infosets of a subgame, `strategy` at the rest. -/
def
  resolve
    (solved   : Strategy I)
    (strategy : Strategy I)
    (inside   : Finset I)
  :
    Strategy I
  :=
    fun info =>
      if info ∈ inside
      then solved info
      else strategy info

theorem
  resolve_self
    (strategy : Strategy I)
    (inside   : Finset I)
  :
    strategy.resolve strategy inside = strategy
  :=
    funext fun _ => ite_self _

/-- A deviation in a subgame is a deviation from the strategy there and above it. -/
theorem
  resolve_splice
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (inside     : Finset I)
    (player     : P)
  :
    (comparator.splice strategy player).resolve strategy inside =
    (comparator.resolve strategy inside).splice strategy player
  :=
    funext fun info => by
      by_cases member : info ∈ inside
      · simp [resolve, splice, member]
      · simp [resolve, splice, member]

end Strategy
