import Mccfr.InfosetPast
import Mccfr.Info.Relabel

/-- An infoset of a game before which chance deals one of the states `S`. -/
def
  Deal
    (I : Type*)
    [Info I E P]
    (_ : Type*)
  :
    Type _
  :=
    I

namespace Deal

variable
  [Info I E P]
  {S : Type*}

instance
  :
    DecidableEq (Deal I S)
  :=
    inferInstanceAs (DecidableEq I)

instance
  [Fintype I]
  :
    Fintype (Deal I S)
  :=
    inferInstanceAs (Fintype I)

variable
  [Fintype S]

/-- A player's menu is what it was: only chance deals a state. -/
instance
  :
    Info (Deal I S) (E ⊕ S) P
  where
    menu info     := (Info.menu (I := I) info).map Function.Embedding.inl
    player info   := Info.player (I := I) info
    nonempty info := (Info.nonempty (I := I) info).map

/-- An infoset, after the deal. -/
abbrev
  play
    (info : I)
  :
    Deal I S
  :=
    info

/-- After the deal the edges are what they were. -/
noncomputable def
  edges
    {info : I}
  :
    Menu info ≃ Menu (play info : Deal I S)
  :=
    Info.relabel (Info.menu info) Function.Embedding.inl

/-- The same choice, after the deal. -/
noncomputable def
  lift
    (choice : Choice I)
  :
    Choice (Deal I S)
  :=
    ⟨play choice.1, edges choice.2⟩

/-- After the deal every infoset's player did before it what it did without the deal. -/
noncomputable def
  past
    (past : InfosetPast I)
  :
    InfosetPast (Deal I S)
  :=
    fun info => (past info).map (lift (I := I))

end Deal
