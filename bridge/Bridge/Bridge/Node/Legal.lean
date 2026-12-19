import Bridge.Bridge.Node

namespace Bridge

variable
  [Info I E P]

/-- Wherever play continues, some joint action is legal. -/
theorem
  exists_isLegalJoint
    (game      : Game I)
    (continues : ¬ Stops game)
  :
    ∃ joint : P → Option E, Allows game joint
  :=
    match game with
    | Game.leaf _      => absurd trivial continues
    | Game.roll _ _    => ⟨fun _ => none, fun _ => not_false⟩
    | Game.move info _ => by
      obtain ⟨a, legal⟩ := Info.nonempty info
      refine ⟨fun player => if Info.player info = player then some a else none, fun player => ?_⟩
      by_cases mine : Info.player info = player
      · simp only [mine, ↓reduceIte]
        exact ⟨mine, legal⟩
      · simp only [mine, ↓reduceIte]
        exact mine

/-- At most one player moves at a node. -/
theorem
  eq_of_acts
    (game   : Game I)
    {first  : P}
    {second : P}
    (former : Acts game first)
    (latter : Acts game second)
  :
    first = second
  :=
    match game with
    | Game.leaf _   => absurd former not_false
    | Game.roll _ _ => absurd former not_false
    | Game.move _ _ => former.symm.trans latter

/-- At a decision node, only its mover acts. -/
theorem
  not_acts_of_move
    {game   : Game I}
    {info   : I}
    {child  : Menu info → Game I}
    (here   : game = Game.move info child)
    {player : P}
    (apart  : player ≠ Info.player info)
  :
    ¬ Acts game player
  :=
    by
    rw [here]
    exact fun acts => apart acts.symm

/-- An idle player contributes nothing to a legal joint action. -/
theorem
  eq_none_of_isLegalJoint
    {game   : Game I}
    {joint  : P → Option E}
    {player : P}
    (legal  : Allows game joint)
    (idle   : ¬ Acts game player)
  :
    joint player = none
  :=
    by
    refine Option.eq_none_iff_forall_ne_some.mpr fun a chosen => ?_
    have allowed := legal player
    rw [chosen] at allowed
    exact idle allowed.1

/-- The mover contributes an edge to a legal joint action. -/
theorem
  exists_some_of_isLegalJoint
    {game   : Game I}
    {joint  : P → Option E}
    (legal  : Allows game joint)
    {player : P}
    (moves  : Acts game player)
  :
    ∃ a, joint player = some a
  :=
    by
    refine Option.ne_none_iff_exists'.mp fun idle => ?_
    have allowed := legal player
    rw [idle] at allowed
    exact allowed moves

end Bridge
