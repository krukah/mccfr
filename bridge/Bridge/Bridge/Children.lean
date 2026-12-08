import Bridge.Bridge.Extend
import Bridge.Bridge.Finite
import Bridge.Bridge.Cover
import GameTheory.Protocol.HistoryBackward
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

noncomputable instance
  (game : Game I)
  :
    Fintype (execution game).History
  :=
    Fintype.ofFinite _

/-- At a chance node, everyone standing down is legal. -/
theorem
  legal_roll
    (game    : Game I)
    (history : (execution game).History)
    {odds    : Simplex E}
    {child   : E → Game I}
    (here    : sub game history.state = Game.roll odds child)
  :
    (execution game).Legal history.state fun _ => none
  :=
    by
    have legal : ¬ Stops (sub game history.state) ∧ ∀ player, ¬ Acts (sub game history.state) player := by
      rw [here]
      exact ⟨not_false, fun _ => not_false⟩
    exact legal

/-- At a chance node, an edge of positive odds is realized. -/
theorem
  realized_roll
    (game    : Game I)
    (history : (execution game).History)
    {odds    : Simplex E}
    {child   : E → Game I}
    (here    : sub game history.state = Game.roll odds child)
    (e       : { e : E // odds.density e ≠ 0 })
  :
    e.1 :: history.state ∈ ((execution game).step history.state ⟨_, legal_roll game history here⟩).support
  :=
    by
    rw [
      step_roll game here,
      PMF.support_map
    ]
    exact ⟨e.1, (mem_support_pmf odds e.1).mpr e.2, rfl⟩

/-- The history one drawn edge further from a chance node. -/
noncomputable def
  rolled
    (game    : Game I)
    (history : (execution game).History)
    {odds    : Simplex E}
    {child   : E → Game I}
    (here    : sub game history.state = Game.roll odds child)
    (e       : { e : E // odds.density e ≠ 0 })
  :
    (execution game).History
  :=
    history.extend (legal_roll game history here) (realized_roll game history here e)

/-- At a decision node, the lifted edge is realized. -/
theorem
  realized_move
    (game    : Game I)
    (history : (execution game).History)
    {info    : I}
    {child   : Menu info → Game I}
    (here    : sub game history.state = Game.move info child)
    (a       : Menu info)
  :
    a.1 :: history.state ∈ ((execution game).step history.state ⟨_, legal_move game history here a⟩).support
  :=
    by
    rw [
      step_move game here _ (a := a.1) (by simp only [here, lift, ↓reduceIte]),
      PMF.support_pure
    ]
    exact rfl

/-- The history one chosen edge further from a decision node. -/
noncomputable def
  moved
    (game    : Game I)
    (history : (execution game).History)
    {info    : I}
    {child   : Menu info → Game I}
    (here    : sub game history.state = Game.move info child)
    (a       : Menu info)
  :
    (execution game).History
  :=
    history.extend (legal_move game history here a) (realized_move game history here a)

/-- A sum over the histories a history reaches is its own term plus the sums over its one-step extensions, when
`target` lists each realized next state once. -/
theorem
  sum_indicator_historyReaches
    (game     : Game I)
    (history  : (execution game).History)
    {Index    : Type*}
    [Fintype Index]
    (joint    : Index → P → Option E)
    (legal    : ∀ i, (execution game).Legal history.state (joint i))
    (target   : Index → List E)
    (realized : ∀ i, target i ∈ ((execution game).step history.state ⟨joint i, legal i⟩).support)
    (measure  : (execution game).History → ℝ)
    (covers   :
      ∀ (other   : P → Option E)
        (allowed : (execution game).Legal history.state other)
        (reached : List E),
      reached ∈ ((execution game).step history.state ⟨other, allowed⟩).support →
      ∃ i, target i = reached)
    (apart    : Function.Injective target)
  :
    ∑ later, (Set.ofPred ((execution game).HistoryReaches history)).indicator measure later =
    measure history +
    ∑ i, ∑ later,
      (Set.ofPred ((execution game).HistoryReaches (history.extend (legal i) (realized i)))).indicator measure later
  :=
    sum_indicator_reaches measure ⟨0, .refl 0 history⟩
      (fun _ ⟨_, reach⟩ => Nat.not_succ_le_self _ reach.trace_length_le)
      (fun i _ ⟨fuel, reach⟩ => ⟨fuel + 1, .step (joint i) (legal i) (realized i) reach⟩)
      (fun later ⟨_, reach⟩ distinct => by
        obtain same | ⟨other, allowed, reached, drawn, rest, below⟩ := reach.eq_or_step
        · exact absurd same.symm distinct
        · obtain ⟨i, rfl⟩ := covers other allowed reached drawn
          have same : history.extend allowed drawn = history.extend (legal i) (realized i) := history_ext game rfl
          exact ⟨i, rest, same ▸ below⟩)
      (fun _ _ _ ⟨_, forth⟩ ⟨_, back⟩ =>
        apart (congrArg (fun other => other.state) (forth.eq_start_of_same_length back rfl)))

end Bridge
