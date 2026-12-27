import Mccfr.Info

/-- An infoset of a game whose menus may have gained off-tree actions: `told` is the infoset a blueprint reads it as,
its off-tree actions read as their stand-ins, and `offer` the off-tree actions on its menu. -/
def
  Nest
    {I : Type*}
    {J : Type*}
    {O : Type*}
    (_ : J → I)
    (_ : J → Finset O)
  :
    Type _
  :=
    J

namespace Nest

variable
  [Info I E P]
  {J     : Type*}
  {O     : Type*}
  {told  : J → I}
  {offer : J → Finset O}

instance
  [DecidableEq J]
  :
    DecidableEq (Nest told offer)
  :=
    inferInstanceAs (DecidableEq J)

instance
  [Fintype J]
  :
    Fintype (Nest told offer)
  :=
    inferInstanceAs (Fintype J)

end Nest
