import Mccfr.Draw.Single
import Mccfr.Simplex.Mean
import Mccfr.Simplex.Total
import Mccfr.Game.Cfactual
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

/-- External sampling for `player`: explore its edges, draw chance by odds and the others by `strategy`.
Each draw yields counterfactual values and the node's value. Rust: `ExternalSampling`. -/
noncomputable def
  sample
    (strategy : Strategy I)
    (player   : P)
    (game     : Game I)
  :
    Simplex (Draw I)
  :=
    match game with
    | leaf reward     => Simplex.pure (0, reward player)
    | roll odds child => odds.bind fun e => (child e).sample strategy player
    | move info child => if Info.player info = player
      then Simplex.total fun a => ((child a).sample strategy player).map (Draw.single strategy info a)
      else (strategy info).bind fun a => (child a).sample strategy player

end Game
