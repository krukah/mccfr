import Mccfr.Draw.Single
import Mccfr.Simplex.Total
import Mccfr.Game
namespace Game

variable
  [DecidableEq E]
  [Info I E P]

/-- External sampling for `player` that draws the others' edges by `proposal` instead of `strategy`: what lies below
an edge so drawn is scaled by how much likelier the strategy is to take it. -/
noncomputable def
  importanceSampling
    (proposal : Strategy I)
    (strategy : Strategy I)
    (player   : P)
    (game     : Game I)
  :
    Simplex (Draw I)
  :=
    match game with
    | leaf reward     => Simplex.pure (0, reward player)
    | roll odds child => odds.bind fun e => (child e).importanceSampling proposal strategy player
    | move info child => if Info.player info = player
      then Simplex.total fun a =>
        ((child a).importanceSampling proposal strategy player).map (Draw.single strategy info a)
      else (proposal info).bind fun a =>
        ((child a).importanceSampling proposal strategy player).map fun draw =>
          ((strategy info).density a / (proposal info).density a) • draw

end Game
