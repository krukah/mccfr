import Mccfr.Sprout
import Mccfr.Nest.Info
import Mccfr.Simplex.Map
namespace Sprout

variable
  [Info I E P]
  {J     : Type*}
  {O     : Type*}
  {told  : J → I}
  {offer : J → Finset O}
  [DecidableEq J]
  [Fintype O]

/-- The game to solve: every off-tree action on offer is an edge of its menu. Chance never deals one. -/
noncomputable def
  game
    (sprout : Sprout told offer)
  :
    Game (Nest told offer)
  :=
    match sprout with
    | leaf reward           => .leaf reward
    | roll odds child       => .roll (Simplex.map Sum.inl odds) (Sum.elim (fun e => (child e).game) fun _ => .leaf 0)
    | move info child extra => .move info fun a =>
      Sum.elim (fun a => (child a).game) (fun o => (extra o).game) (Nest.split.symm a)

end Sprout
