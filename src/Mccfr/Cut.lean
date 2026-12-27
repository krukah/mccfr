import Mccfr.Game

/-- A finite game tree cut at a horizon: where it stops, `label` is what each player knows there and `rest` is the
game still to play. -/
inductive
  Cut
    (I : Type*)
    [Info I E P]
    (H : Type*)
  where
  | leaf (reward : P → ℝ)
  | roll (odds   : Simplex E) (child : E         → Cut I H)
  | move (info   : I)         (child : Menu info → Cut I H)
  | stop (label  : P → H)     (rest  : Game I)

namespace Cut

variable
  [Info I E P]
  {H : Type*}

/-- The whole game: forget where the tree was cut. -/
def
  whole
    (cut : Cut I H)
  :
    Game I
  :=
    match cut with
    | leaf reward     => .leaf reward
    | roll odds child => .roll odds fun e => (child e).whole
    | move info child => .move info fun a => (child a).whole
    | stop _    rest  => rest

end Cut
