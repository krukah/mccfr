import Bridge.Bridge.Fiber

namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

variable
  {game    : Game I}
  {profile : GameTheory.Profile (information game).behavioralSignature}
  {who     : P}
  {info    : I}
  {a       : Menu info}
  {history : (execution game).History}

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
