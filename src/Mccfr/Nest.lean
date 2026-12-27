import Mccfr.Info.Menu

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

variable
  [DecidableEq J]
  [Fintype O]

/-- The menu is the blueprint's, and whatever is on offer beside it. -/
instance
  :
    Info (Nest told offer) (E ⊕ O) P
  where
    menu info     := (Info.menu (told info)).disjSum (offer info)
    player info   := Info.player (told info)
    nonempty info := (Info.nonempty (told info)).elim fun _ inside => ⟨_, Finset.inl_mem_disjSum.mpr inside⟩

/-- An edge of the menu is one of the blueprint's, or an off-tree action on offer. -/
noncomputable def
  split
    {info : Nest told offer}
  :
    Menu (told info) ⊕ { o : O // o ∈ offer info } ≃ Menu info
  :=
    Equiv.symm (Equiv.subtypeSum.trans (Equiv.sumCongr
      (Equiv.subtypeEquivRight fun _ => Finset.inl_mem_disjSum)
      (Equiv.subtypeEquivRight fun _ => Finset.inr_mem_disjSum)))

end Nest
