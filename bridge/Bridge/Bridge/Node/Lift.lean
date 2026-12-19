import Bridge.Bridge.Node
import Bridge.Bridge.Node.Legal

namespace Bridge

variable
  [Info I E P]

/-- The joint action that takes edge `e`: the node's mover plays it, everyone else stands down. -/
def
  lift
    (game   : Game I)
    (e      : E)
    (player : P)
  :
    Option E
  :=
    match game with
    | Game.leaf _      => none
    | Game.roll _ _    => none
    | Game.move info _ =>
      if Info.player info = player
      then some e
      else none


/-- A realized step extends the path by one edge, and the joint action is that edge's lift. -/
theorem
  exists_cons_of_mem_support_step
    (game      : Game I)
    (path      : List E)
    {joint     : P → Option E}
    (continues : ¬ Stops game)
    (legal     : Allows game joint)
    {target    : List E}
    (realized  : target ∈ (step game path joint).support)
  :
    ∃ e, target = e :: path ∧ joint = lift game e
  :=
    match game with
    | Game.leaf _      => absurd trivial continues
    | Game.roll _ _    => by
      rw [
        step,
        PMF.support_map
      ] at realized
      obtain ⟨e, _, extended⟩ := realized
      exact ⟨e, extended.symm, funext fun player => eq_none_of_isLegalJoint legal not_false⟩
    | Game.move info _ => by
      obtain ⟨a, chosen⟩ := exists_some_of_isLegalJoint legal (rfl : Acts (Game.move info _) (Info.player info))
      simp only [step, chosen, PMF.support_pure, Set.mem_singleton_iff] at realized
      refine ⟨a, realized, funext fun player => ?_⟩
      by_cases mine : Info.player info = player
      · obtain rfl := mine
        simp only [lift, ↓reduceIte, chosen]
      · simp only [lift, mine, ↓reduceIte]
        exact eq_none_of_isLegalJoint legal mine

/-- At a decision node, lifting an edge on the menu is legal. -/
theorem
  allows_lift
    (info  : I)
    (child : Menu info → Game I)
    (a     : Menu info)
  :
    Allows (Game.move info child) (lift (Game.move info child) a.1)
  :=
    by
    intro player
    by_cases mine : Info.player info = player
    · simp only [lift, mine, ↓reduceIte]
      exact ⟨mine, a.2⟩
    · simp only [lift, mine, ↓reduceIte]
      exact mine

end Bridge
