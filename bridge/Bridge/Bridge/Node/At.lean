import Bridge.Bridge.Node

namespace Bridge

variable
  [Info I E P]

/-- The node is a decision at `info`. -/
def
  At
    (info : I)
    (game : Game I)
  :
    Prop
  :=
    match game with
    | Game.leaf _      => False
    | Game.roll _ _    => False
    | Game.move node _ => node = info

/-- A decision at `info` is a decision node there. -/
theorem
  exists_move_of_at
    {info  : I}
    (game  : Game I)
    (found : At info game)
  :
    ∃ child, game = Game.move info child
  :=
    match game with
    | Game.leaf _          => absurd found not_false
    | Game.roll _ _        => absurd found not_false
    | Game.move node child => by
      obtain rfl : node = info := found
      exact ⟨child, rfl⟩

end Bridge
