import Mccfr.Game.Sample
namespace Game

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [DecidableEq P]
  [DecidableEq I]
  [DecidableEq E]
  [Fintype E]
  [Fintype P]
  [Info I E P]

/-- Outcome sampling for `player`: draw one edge at every node, its own by `explore`, chance by odds and the
others by `strategy`, and weight what its own draw records by the inverse of the edge's probability. -/
noncomputable abbrev
  outcome
    (explore  : Strategy I)
    (strategy : Strategy I)
    (player   : P)
    (game     : Game I)
  :
    Simplex (Draw I)
  :=
    game.walk (fun info draws => (explore info).bind fun a => (draws a).map fun draw =>
      ((explore info).density a)⁻¹ • Draw.single strategy info a draw) strategy player

end Game
