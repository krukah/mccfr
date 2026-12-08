import Bridge.Bridge.Reach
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

/-- A history is in a mover's information fiber exactly when it reached a decision at the infoset. -/
theorem
  infoOf_eq_some_iff
    (game    : Game I)
    (history : (execution game).History)
    {who     : P}
    (info    : { info : I // Info.player info = who })
  :
    (information game).infoOf who history.trace = some info ↔ At info.1 (sub game history.state)
  :=
    by
    rw [infoOf_signals]
    refine ⟨fun seen => ?_, fun found => ?_⟩
    · obtain ⟨child, there⟩ := exists_move_of_view (sub game history.state) seen
      rw [there]
      exact rfl
    · obtain ⟨child, there⟩ := exists_move_of_at (sub game history.state) found
      rw [there]
      simp only [
        view,
        info.2,
        ↓reduceDIte
      ]

/-- What a history contributes to an edge's counterfactual value: at the infoset, the counterfactual reach times the
value the edge leads to; elsewhere nothing. -/
noncomputable def
  weight
    (game    : Game I)
    (profile : GameTheory.Profile (information game).behavioralSignature)
    (who     : P)
    (info    : I)
    (a       : Menu info)
  :
    (execution game).History → ℝ
  :=
    (Set.ofPred fun history : (execution game).History => At info (sub game history.state)).indicator fun history =>
      counterfactualReach game profile who history *
      (sub game (a.1 :: history.state)).value (strategy game profile) who

/-- The contributions of the histories a history reaches. -/
noncomputable def
  below
    (game    : Game I)
    (profile : GameTheory.Profile (information game).behavioralSignature)
    (who     : P)
    (info    : I)
    (a       : Menu info)
    (history : (execution game).History)
  :
    ℝ
  :=
    ∑ later, (Set.ofPred ((execution game).HistoryReaches history)).indicator (weight game profile who info a) later

variable
  {game    : Game I}
  {profile : GameTheory.Profile (information game).behavioralSignature}
  {who     : P}
  {info    : I}
  {a       : Menu info}
  {history : (execution game).History}

theorem
  weight_of_not_at
    (away : ¬ At info (sub game history.state))
  :
    weight game profile who info a history = 0
  :=
    Set.indicator_of_notMem (s := Set.ofPred fun history : (execution game).History => At info (sub game history.state))
      away _

theorem
  weight_of_at
    {child : Menu info → Game I}
    (here  : sub game history.state = Game.move info child)
  :
    weight game profile who info a history =
    counterfactualReach game profile who history * (child a).value (strategy game profile) who
  :=
    by
    have found : At info (sub game history.state) := by
      rw [here]
      exact rfl
    rw [
      weight,
      Set.indicator_of_mem (s := Set.ofPred fun history : (execution game).History => At info (sub game history.state))
        found,
      sub_cons_move here a
    ]

/-- A leaf reaches only itself. -/
theorem
  below_leaf
    (stopped : Stops (sub game history.state))
  :
    below game profile who info a history = weight game profile who info a history
  :=
    by
    rw [
      below,
      Finset.sum_eq_single history
        (fun later _ apart => Set.indicator_of_notMem (s := Set.ofPred ((execution game).HistoryReaches history))
          (fun reached => apart (reached.choose_spec.eq_of_terminal stopped)) _)
        (fun absent => absurd (Finset.mem_univ history) absent),
      Set.indicator_of_mem (s := Set.ofPred ((execution game).HistoryReaches history))
        ⟨0, GameTheory.Protocol.ExecutionProtocol.ReachesWithin.refl 0 history⟩
    ]

/-- A chance node reaches itself and what its drawn edges reach. -/
theorem
  below_roll
    {odds  : Simplex E}
    {child : E → Game I}
    (here  : sub game history.state = Game.roll odds child)
  :
    below game profile who info a history =
    weight game profile who info a history +
    ∑ e, below game profile who info a (rolled game history here e)
  :=
    by
    simp only [below]
    rw [
      sum_indicator_historyReaches game history (fun _ _ => none) (fun _ => legal_roll game history here)
        (fun e => e.1 :: history.state) (realized_roll game history here) _
        (fun other allowed reached drawn => by
          obtain ⟨e, rfl⟩ := exists_drawn_of_mem_support_step_roll game here ⟨other, allowed⟩ drawn
          exact ⟨e, rfl⟩)
        (fun _ _ same => Subtype.ext (List.cons.inj same).1)
    ]
    exact rfl

/-- A decision node reaches itself and what its menu's edges reach. -/
theorem
  below_move
    {node  : I}
    {child : Menu node → Game I}
    (here  : sub game history.state = Game.move node child)
  :
    below game profile who info a history =
    weight game profile who info a history +
    ∑ chosen, below game profile who info a (moved game history here chosen)
  :=
    by
    simp only [below]
    rw [
      sum_indicator_historyReaches game history (fun chosen => lift (sub game history.state) chosen.1)
        (legal_move game history here) (fun chosen => chosen.1 :: history.state) (realized_move game history here) _
        (fun other allowed reached drawn => by
          obtain ⟨chosen, rfl⟩ := exists_cons_of_mem_support_step_move game here ⟨other, allowed⟩ drawn
          exact ⟨chosen, rfl⟩)
        (fun _ _ same => Subtype.ext (List.cons.inj same).1)
    ]
    exact rfl

end Bridge
