import Mccfr.Info.Menu
import Mccfr.Nest
namespace Nest

variable
  [Info I E P]
  {J     : Type*}
  {O     : Type*}
  {told  : J → I}
  {offer : J → Finset O}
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

/-- One of the blueprint's edges, on a menu that may offer more. -/
noncomputable def
  keep
    {info : Nest told offer}
    (edge : Menu (told info))
  :
    Menu info
  :=
    split (Sum.inl edge)

end Nest
