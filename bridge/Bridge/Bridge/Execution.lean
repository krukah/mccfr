import Bridge.Bridge.Sub
import Bridge.Bridge.Node
import GameTheory.Languages.EFG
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

/-- A game as GameTheory's execution protocol: a state is the path from the root, most recent edge first. -/
noncomputable abbrev
  execution
    (game : Game I)
  :
    GameTheory.Protocol.ExecutionProtocol P
  where
    State     := List E
    Action    := fun _ => E
    init      := []
    active    := fun path => Acts (sub game path)
    available := fun path _ => Set.ofPred (Offers (sub game path))
    terminal  := fun path => Stops (sub game path)
    step      := fun path joint => step (sub game path) path joint.1
    progress  := fun path continues => exists_isLegalJoint (sub game path) continues

/-- Every reachable path has one history: the protocol is a tree. -/
theorem
  isTreeShaped_execution
    (game : Game I)
  :
    (execution game).IsTreeShaped
  :=
    GameTheory.Protocol.ExecutionProtocol.isTreeShaped_of_predecessor_unique
      (fun path joint legal realized => by
        obtain ⟨e, extended, _⟩ := exists_cons_of_mem_support_step (sub game path) path legal.1 legal.2 realized
        exact List.cons_ne_nil e path extended.symm)
      (fun {target former latter first second} formerLegal latterLegal formerRealized latterRealized => by
        obtain ⟨a, formerExtended, formerLift⟩ :=
          exists_cons_of_mem_support_step (sub game former) former formerLegal.1 formerLegal.2 formerRealized
        obtain ⟨b, latterExtended, latterLift⟩ :=
          exists_cons_of_mem_support_step (sub game latter) latter latterLegal.1 latterLegal.2 latterRealized
        obtain ⟨rfl, rfl⟩ := List.cons.inj (formerExtended.symm.trans latterExtended)
        exact ⟨rfl, formerLift.trans latterLift.symm⟩)

end Bridge
