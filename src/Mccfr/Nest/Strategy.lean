import Mccfr.Nest
import Mccfr.Simplex.Bind
import Mccfr.Strategy.Splice
namespace Nest

variable
  [Info I E P]
  {J     : Type*}
  {O     : Type*}
  {told  : J → I}
  {offer : J → Finset O}
  [DecidableEq J]
  [Fintype O]

/-- One of the blueprint's edges, on a menu that may offer more. -/
noncomputable def
  keep
    {info : Nest told offer}
    (edge : Menu (told info))
  :
    Menu info
  :=
    split (Sum.inl edge)

/-- The blueprint read where a game has left it: at every infoset it plays what it plays at the one it is `told` of,
and never an off-tree action. -/
noncomputable def
  pull
    (blueprint : Strategy I)
  :
    Strategy (Nest told offer)
  :=
    fun info => (blueprint (told info)).map keep

/-- Deviating from a blueprint and reading it there is reading both and deviating. -/
theorem
  pull_splice
    (comparator : Strategy I)
    (blueprint  : Strategy I)
    (player     : P)
  :
    (pull (comparator.splice blueprint player) : Strategy (Nest told offer)) =
    (pull comparator).splice (pull blueprint) player
  :=
    funext fun info => apply_ite (Simplex.map keep) (Info.player (told info) = player) _ _

end Nest
