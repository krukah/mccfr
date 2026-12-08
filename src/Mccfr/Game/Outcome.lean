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
others by `strategy`, and weight what its own draw records by the inverse of the edge's probability. Each draw
yields counterfactual values and the node's value along one path to a leaf. -/
noncomputable def
  outcome
    (explore  : Strategy I)
    (strategy : Strategy I)
    (player   : P)
    (game     : Game I)
  :
    Simplex (Draw I)
  :=
    match game with
    | leaf reward     => Simplex.pure (0, reward player)
    | roll odds child => odds.bind fun e => (child e).outcome explore strategy player
    | move info child => if Info.player info = player
      then (explore info).bind fun a => ((child a).outcome explore strategy player).map fun draw =>
        ((explore info).density a)⁻¹ • Draw.single strategy info a draw
      else (strategy info).bind fun a => (child a).outcome explore strategy player

end Game
