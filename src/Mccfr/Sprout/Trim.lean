import Mccfr.Sprout
namespace Sprout

variable
  [Info I E P]
  {J     : Type*}
  {O     : Type*}
  {told  : J → I}
  {offer : J → Finset O}

/-- The game the blueprint was trained on: forget every off-tree action. -/
def
  trim
    (sprout : Sprout told offer)
  :
    Game I
  :=
    match sprout with
    | leaf reward       => .leaf reward
    | roll odds child   => .roll odds        fun e => (child e).trim
    | move info child _ => .move (told info) fun a => (child a).trim

end Sprout
