import Bridge.Bridge.Extend
import Bridge.Bridge.CutZeroOdds
import Bridge.Bridge.Utility
namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

/-- From any history that reached `node`, every leaf of the pruned node pays as `pays` asks. -/
def
  PaysAtNode
    (game : Game I)
    (pays : (P → ℝ) → Prop)
    (node : Game I)
  :
    Prop
  :=
    ∀ history : (execution game).History,
    sub game history.state = node →
    (cutZeroOdds node).Leaves pays

variable
  {game : Game I}
  {pays : (P → ℝ) → Prop}

theorem
  paysAtNode_leaf
    (all    : ∀ history, pays (utility game history))
    (reward : P → ℝ)
  :
    PaysAtNode game pays (Game.leaf reward)
  :=
    by
    intro history here
    have paid := all history
    rw [
      utility,
      here
    ] at paid
    exact paid

theorem
  paysAtNode_roll
    (zero     : pays 0)
    (odds     : Simplex E)
    (child    : E → Game I)
    (previous : ∀ e, PaysAtNode game pays (child e))
  :
    PaysAtNode game pays (Game.roll odds child)
  :=
    by
    intro history here
    simp only [
      cutZeroOdds,
      Game.Leaves
    ]
    intro e
    by_cases cut : odds.density e = 0
    · simp only [
        cut,
        ↓reduceIte,
        Game.Leaves
      ]
      exact zero
    · obtain ⟨next, reached, _⟩ := exists_history_roll game history here e cut
      simp only [
        cut,
        ↓reduceIte
      ]
      exact previous e next (by
        rw [reached]
        exact sub_cons_roll here e)

theorem
  paysAtNode_move
    (info     : I)
    (child    : Menu info → Game I)
    (previous : ∀ a, PaysAtNode game pays (child a))
  :
    PaysAtNode game pays (Game.move info child)
  :=
    by
    intro history here
    simp only [
      cutZeroOdds,
      Game.Leaves
    ]
    intro a
    obtain ⟨next, reached, _⟩ := exists_history_move game history here a
    exact previous a next (by
      rw [reached]
      exact sub_cons_move here a)

/-- What GameTheory's utility satisfies at every history, every leaf of the pruned game satisfies. -/
theorem
  leaves_cutZeroOdds
    (game : Game I)
    (pays : (P → ℝ) → Prop)
    (zero : pays 0)
    (all  : ∀ history, pays (utility game history))
  :
    (cutZeroOdds game).Leaves pays
  :=
    by
    have each : ∀ node, PaysAtNode game pays node := by
      intro node
      induction node with
      | leaf reward =>
        exact paysAtNode_leaf all reward
      | roll odds child previous =>
        exact paysAtNode_roll zero odds child previous
      | move info child previous =>
        exact paysAtNode_move info child previous
    exact each game (execution game).initHistory rfl

end Bridge
