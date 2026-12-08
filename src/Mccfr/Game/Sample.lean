import Mccfr.Draw.Single
import Mccfr.Simplex.Total
import Mccfr.Game.Walk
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

/-- External sampling for `player`: explore its edges, draw chance by odds and the others by `strategy`. -/
noncomputable abbrev
  sample
    (strategy : Strategy I)
    (player   : P)
    (game     : Game I)
  :
    Simplex (Draw I)
  :=
    game.walk (fun info draws => Simplex.total fun a => (draws a).map (Draw.single strategy info a)) strategy player

end Game
