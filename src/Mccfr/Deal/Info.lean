import Mccfr.Deal
import Mccfr.Info.Menu
import Mccfr.Info.Relabel
namespace Deal

variable
  [Info I E P]
  {S : Type*}
  [Fintype S]

/-- A player's menu is what it was: only chance deals a state. -/
instance
  :
    Info (Deal I S) (E ⊕ S) P
  where
    menu info     := (Info.menu (I := I) info).map Function.Embedding.inl
    player info   := Info.player (I := I) info
    nonempty info := (Info.nonempty (I := I) info).map

/-- After the deal the edges are what they were. -/
noncomputable def
  edges
    {info : I}
  :
    Menu info ≃ Menu (play info : Deal I S)
  :=
    Info.relabel (Info.menu info) Function.Embedding.inl

end Deal
