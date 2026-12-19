import Bridge.Bridge.Step

namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

/-- A realized step from a decision node takes an edge on its menu. -/
theorem
  exists_cons_of_mem_support_step_move
    (game     : Game I)
    {path     : List E}
    {info     : I}
    {child    : Menu info → Game I}
    (here     : sub game path = Game.move info child)
    (joint    : { joint : P → Option E // (execution game).Legal path joint })
    {target   : List E}
    (realized : target ∈ ((execution game).step path joint).support)
  :
    ∃ a : Menu info, target = a.1 :: path
  :=
    by
    have moves   : Acts (sub game path) (Info.player info) := by
      rw [here]
      exact rfl
    have allowed : Allows (sub game path) joint.1 := joint.2.2
    obtain ⟨a, chosen⟩ := exists_some_of_isLegalJoint allowed moves
    have offered := allowed (Info.player info)
    rw [chosen] at offered
    have legal   : Offers (sub game path) a := offered.2
    rw [here] at legal
    rw [
      step_move game here joint chosen,
      PMF.support_pure
    ] at realized
    exact ⟨⟨a, legal⟩, realized⟩

/-- A realized step from a decision node lifts an edge on its menu. -/
theorem
  exists_lift_of_mem_support_step_move
    (game     : Game I)
    {path     : List E}
    {info     : I}
    {child    : Menu info → Game I}
    (here     : sub game path = Game.move info child)
    (joint    : { joint : P → Option E // (execution game).Legal path joint })
    {target   : List E}
    (realized : target ∈ ((execution game).step path joint).support)
  :
    ∃ a : Menu info, target = a.1 :: path ∧ joint.1 = lift (Game.move info child) a.1
  :=
    by
    obtain ⟨a, extended⟩ := exists_cons_of_mem_support_step_move game here joint realized
    obtain ⟨e, same, lifted⟩ := exists_cons_of_mem_support_step (sub game path) path joint.2.1 joint.2.2 realized
    obtain ⟨rfl, _⟩ := List.cons.inj (same.symm.trans extended)
    rw [here] at lifted
    exact ⟨a, extended, lifted⟩

end Bridge
