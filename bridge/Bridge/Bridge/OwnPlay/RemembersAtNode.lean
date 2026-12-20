import Bridge.Bridge.OwnPlay

namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

/-- From any history that reached `node`, the pruned node recalls: each mover has seen exactly its infoset's past. -/
def
  RemembersAtNode
    (game : Game I)
    (node : Game I)
  :
    Prop
  :=
    ∀ history,
    sub game history.state = node →
    (cutZeroOdds node).Recalls (past game) (record game history)

theorem
  remembersAtNode_leaf
    {game   : Game I}
    (reward : P → ℝ)
  :
    RemembersAtNode game (Game.leaf reward)
  :=
    fun _ _ => trivial

theorem
  remembersAtNode_roll
    {game     : Game I}
    (odds     : Simplex E)
    (child    : E → Game I)
    (previous : ∀ e, RemembersAtNode game (child e))
  :
    RemembersAtNode game (Game.roll odds child)
  :=
    by
    intro history here
    simp only [
      cutZeroOdds,
      Game.Recalls
    ]
    intro e
    by_cases zero : odds.density e = 0
    · simp only [
        zero,
        ↓reduceIte,
        Game.Recalls
      ]
    · obtain ⟨next, reached, same⟩ := exists_history_roll game history here e zero
      have below := previous e next (by
        rw [reached]
        exact sub_cons_roll here e)
      simp only [
        zero,
        ↓reduceIte
      ]
      have kept : record game next = record game history :=
        funext fun player => congrArg (List.filterMap (entry player)) (same player)
      exact kept ▸ below

theorem
  remembersAtNode_move
    {game     : Game I}
    (recalls  : (information game).DecisionRecall)
    (info     : I)
    (child    : Menu info → Game I)
    (previous : ∀ a, RemembersAtNode game (child a))
  :
    RemembersAtNode game (Game.move info child)
  :=
    by
    intro history here
    simp only [
      cutZeroOdds,
      Game.Recalls
    ]
    refine ⟨record_eq_past recalls history here, fun a => ?_⟩
    obtain ⟨next, reached, mine, others⟩ := exists_history_move game history here a
    have below := previous a next (by
      rw [reached]
      exact sub_cons_move here a)
    rw [record_move recalls history here a next mine others] at below
    exact below

/-- GameTheory's decision recalls on the compiled game is our perfect recalls of the pruned game. -/
theorem
  remembersAtNode
    {game    : Game I}
    (recalls : (information game).DecisionRecall)
    (node    : Game I)
  :
    RemembersAtNode game node
  :=
    by
    induction node with
    | leaf reward =>
      exact remembersAtNode_leaf reward
    | roll odds child previous =>
      exact remembersAtNode_roll odds child previous
    | move info child previous =>
      exact remembersAtNode_move recalls info child previous

end Bridge
