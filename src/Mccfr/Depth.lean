import Mccfr.Info.Menu
import Mccfr.Info.Relabel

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

variable
  [DecidableEq H]
  [NeZero D]

/-- Above the horizon a player has the whole game's menu, at the horizon every continuation. -/
instance
  :
    Info (Depth I H D) (E ⊕ Fin D) P
  where
    menu     := Sum.elim (fun info => (Info.menu info).map Function.Embedding.inl)
      fun _ => Finset.univ.map Function.Embedding.inr
    player   := Sum.elim Info.player Prod.fst
    nonempty := Sum.rec (fun info => (Info.nonempty info).map) fun _ => Finset.univ_nonempty.map

/-- Above the horizon the edges are the whole game's. -/
noncomputable def
  edges
    {info : I}
  :
    Menu info ≃ Menu (play info : Depth I H D)
  :=
    Info.relabel (Info.menu info) Function.Embedding.inl

/-- At the horizon the edges are the continuations. -/
noncomputable def
  picks
    {player : P}
    {label  : H}
  :
    Fin D ≃ Menu (pick player label : Depth I H D)
  :=
    (Equiv.subtypeUnivEquiv Finset.mem_univ).symm.trans (Info.relabel Finset.univ Function.Embedding.inr)

end Depth
