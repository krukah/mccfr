import Mccfr.Strategy.Splice
namespace Strategy

variable
  [Info I E P]

/-- `solved` at the infosets of a subgame, `strategy` at the rest. -/
abbrev
  resolve
    (solved   : Strategy I)
    (strategy : Strategy I)
    (inside   : Finset I)
  :
    Strategy I
  :=
    inside.piecewise solved strategy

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
      · simp [splice, member]
      · simp [splice, member]

end Strategy
