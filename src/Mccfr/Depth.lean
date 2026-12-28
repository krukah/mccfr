import Mccfr.Info

/-- Where a player acts in a depth-limited game: at an infoset above the horizon, or at the horizon, where a player
knows its own label and picks one of `D` continuations. -/
def
  Depth
    (I : Type*)
    [Info I E P]
    (H : Type*)
    (_ : ℕ)
  :
    Type _
  :=
    I ⊕ P × H

namespace Depth

variable
  [Info I E P]
  {H : Type*}
  {D : ℕ}

/-- An infoset above the horizon. -/
def
  play
    (info : I)
  :
    Depth I H D
  :=
    Sum.inl info

/-- The horizon, as `player` knows it by its label: what the others picked is not in it. -/
def
  pick
    (player : P)
    (label  : H)
  :
    Depth I H D
  :=
    Sum.inr (player, label)

instance
  [DecidableEq H]
  :
    DecidableEq (Depth I H D)
  :=
    inferInstanceAs (DecidableEq (I ⊕ P × H))

instance
  [Fintype I]
  [Fintype H]
  :
    Fintype (Depth I H D)
  :=
    inferInstanceAs (Fintype (I ⊕ P × H))

end Depth
