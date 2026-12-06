import Bridge.Bridge.Extend
import Bridge.Bridge.Prune
import Bridge.Bridge.Utility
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

/-- From any history that reached `node`, every leaf of the pruned node pays as `pays` asks. -/
def
  Pays
    (game : Game I)
    (pays : (P → ℝ) → Prop)
    (node : Game I)
  :
    Prop
  :=
    ∀ history : (execution game).History,
    sub game history.state = node →
    (prune node).Leaves pays

variable
  {game : Game I}
  {pays : (P → ℝ) → Prop}

theorem
  pays_leaf
    (all    : ∀ history, pays (utility game history))
    (reward : P → ℝ)
  :
    Pays game pays (Game.leaf reward)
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
  pays_roll
    (zero     : pays 0)
    (odds     : Simplex E)
    (child    : E → Game I)
    (previous : ∀ e, Pays game pays (child e))
  :
    Pays game pays (Game.roll odds child)
  :=
    by
    intro history here
    simp only [
      prune,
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
  pays_move
    (info     : I)
    (child    : Menu info → Game I)
    (previous : ∀ a, Pays game pays (child a))
  :
    Pays game pays (Game.move info child)
  :=
    by
    intro history here
    simp only [
      prune,
      Game.Leaves
    ]
    intro a
    obtain ⟨next, reached, _⟩ := exists_history_move game history here a
    exact previous a next (by
      rw [reached]
      exact sub_cons_move here a)

/-- What GameTheory's utility satisfies at every history, every leaf of the pruned game satisfies. -/
theorem
  leaves_prune
    (game : Game I)
    (pays : (P → ℝ) → Prop)
    (zero : pays 0)
    (all  : ∀ history, pays (utility game history))
  :
    (prune game).Leaves pays
  :=
    by
    have each : ∀ node, Pays game pays node := by
      intro node
      induction node with
      | leaf reward =>
        exact pays_leaf all reward
      | roll odds child previous =>
        exact pays_roll zero odds child previous
      | move info child previous =>
        exact pays_move info child previous
    exact each game (execution game).initHistory rfl

end Bridge
