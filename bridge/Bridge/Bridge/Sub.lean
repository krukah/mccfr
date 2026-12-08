import Mccfr
namespace Bridge

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [DecidableEq E]

/-- The child an edge leads to; a leaf, having none, stays, and an edge off the menu pays nothing. -/
def
  next
    (game : Game I)
    (e    : E)
  :
    Game I
  :=
    match game with
    | Game.leaf reward     => Game.leaf reward
    | Game.roll _ child    => child e
    | Game.move info child =>
      if legal : e ∈ Info.menu info
      then child ⟨e, legal⟩
      else Game.leaf 0

/-- The subgame a path of edges leads to, most recent edge first. -/
def
  sub
    (game : Game I)
    (path : List E)
  :
    Game I
  :=
    match path with
    | []        => game
    | e :: path => next (sub game path) e

/-- Below a chance node, an edge leads to its child. -/
theorem
  sub_cons_roll
    {game  : Game I}
    {path  : List E}
    {odds  : Simplex E}
    {child : E → Game I}
    (here  : sub game path = Game.roll odds child)
    (e     : E)
  :
    sub game (e :: path) = child e
  :=
    by
    simp only [
      sub,
      here,
      next
    ]

/-- Below a decision node, a legal edge leads to its child. -/
theorem
  sub_cons_move
    {game  : Game I}
    {path  : List E}
    {info  : I}
    {child : Menu info → Game I}
    (here  : sub game path = Game.move info child)
    (a     : Menu info)
  :
    sub game (a.1 :: path) = child a
  :=
    by
    simp only [
      sub,
      here,
      next,
      a.2,
      ↓reduceDIte
    ]

end Bridge
