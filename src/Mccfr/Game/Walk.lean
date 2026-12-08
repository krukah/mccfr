import Mccfr.Draw
import Mccfr.Strategy
import Mccfr.Simplex.Bind
import Mccfr.Simplex.Pure
import Mccfr.Game
namespace Game

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- A sampled walk for `player`: draw chance by odds and the others by `strategy`, and let `branch` combine the
walks below the player's own nodes. Each draw yields counterfactual values and the node's value. -/
noncomputable def
  walk
    (branch   : ∀ info : I, (Menu info → Simplex (Draw I)) → Simplex (Draw I))
    (strategy : Strategy I)
    (player   : P)
    (game     : Game I)
  :
    Simplex (Draw I)
  :=
    match game with
    | leaf reward     => Simplex.pure (0, reward player)
    | roll odds child => odds.bind fun e => (child e).walk branch strategy player
    | move info child => if Info.player info = player
      then branch info fun a => (child a).walk branch strategy player
      else (strategy info).bind fun a => (child a).walk branch strategy player

end Game
