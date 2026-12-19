import Bridge.Bridge.Node.At
import Bridge.Bridge.Reach
namespace Bridge

variable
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

end Bridge
