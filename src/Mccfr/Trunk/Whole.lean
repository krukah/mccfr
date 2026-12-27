import Mccfr.Trunk
namespace Trunk

variable
  [Info I E P]
  {S : Type*}

/-- The whole game: at every state of the cut, `rest` is what is left to play. -/
def
  whole
    (rest  : S → Game I)
    (trunk : Trunk I S)
  :
    Game I
  :=
    match trunk with
    | leaf reward     => .leaf reward
    | roll odds child => .roll odds fun e => (child e).whole rest
    | move info child => .move info fun a => (child a).whole rest
    | stop state      => rest state

end Trunk
