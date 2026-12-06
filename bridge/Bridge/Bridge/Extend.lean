import Bridge.Bridge.Step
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

/-- A history at a chance node extends along every edge of positive odds, and nobody's own play changes. -/
theorem
  exists_history_roll
    (game    : Game I)
    (history : (execution game).History)
    {odds    : Simplex E}
    {child   : E → Game I}
    (here    : sub game history.state = Game.roll odds child)
    (e       : E)
    (drawn   : odds.density e ≠ 0)
  :
    ∃ next : (execution game).History,
    next.state = e :: history.state
    ∧
    ∀ player, (information game).ownPlay player next.trace = (information game).ownPlay player history.trace
  :=
    by
    have continues : ¬ Stops (sub game history.state) := by
      rw [here]
      exact not_false
    have idle      : ∀ player, ¬ Acts (sub game history.state) player := by
      rw [here]
      exact fun _ => not_false
    have legal     : (execution game).Legal history.state (fun _ => none) := ⟨continues, idle⟩
    have realized  : e :: history.state ∈ ((execution game).step history.state ⟨fun _ => none, legal⟩).support := by
      rw [
        step_roll game here,
        PMF.support_map
      ]
      exact ⟨e, (mem_support_pmf odds e).mpr drawn, rfl⟩
    exact ⟨history.extend legal realized, rfl, fun player => rfl⟩

/-- At a decision node, the mover taking an edge on its menu while everyone else stands down is legal. -/
theorem
  legal_move
    (game    : Game I)
    (history : (execution game).History)
    {info    : I}
    {child   : Menu info → Game I}
    (here    : sub game history.state = Game.move info child)
    (a       : Menu info)
  :
    (execution game).Legal history.state (lift (sub game history.state) a.1)
  :=
    by
    have legal :
        ¬ Stops (sub game history.state) ∧
        Allows (sub game history.state) (lift (sub game history.state) a.1) := by
      rw [here]
      exact ⟨not_false, allows_lift info child a⟩
    exact legal

/-- A history at a decision node extends along every edge of the menu: the mover's own play grows by that edge,
and nobody else's changes. -/
theorem
  exists_history_move
    (game    : Game I)
    (history : (execution game).History)
    {info    : I}
    {child   : Menu info → Game I}
    (here    : sub game history.state = Game.move info child)
    (a       : Menu info)
  :
    ∃ next : (execution game).History,
    next.state = a.1 :: history.state
    ∧
    (information game).ownPlay (Info.player info) next.trace =
    ((information game).infoOf (Info.player info) history.trace, a.1) ::
    (information game).ownPlay (Info.player info) history.trace
    ∧
    ∀ player, Info.player info ≠ player →
    (information game).ownPlay player next.trace = (information game).ownPlay player history.trace
  :=
    by
    have legal    := legal_move game history here a
    have realized : a.1 :: history.state ∈ ((execution game).step history.state ⟨_, legal⟩).support := by
      rw [
        step_move game here _ (a := a.1) (by simp only [here, lift, ↓reduceIte]),
        PMF.support_pure
      ]
      exact rfl
    refine ⟨history.extend legal realized, rfl, ?_, fun player apart => ?_⟩
    · refine ((information game).ownPlay_extend _ history.trace _ legal realized).trans ?_
      simp only [here, lift, ↓reduceIte]
    · refine ((information game).ownPlay_extend _ history.trace _ legal realized).trans ?_
      simp only [here, lift, apart, ↓reduceIte]

end Bridge
