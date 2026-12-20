import Bridge.Bridge.AgreesAtNode
import Bridge.Bridge.SumsAtNode
import Bridge.Bridge.EvaluatesAtNode
import Bridge.Bridge.EvaluatesAtNode.Law
import Bridge.Bridge.Deviate
import GameTheory.Analysis.Protocol.CounterfactualRegret
namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

/-- GameTheory's continuation value from a history, cut off past the game's depth, is our value of the node the
history reached, under the replaced profile read as a strategy. -/
theorem
  behavioralContinuationValue_truncatedRunner
    (game        : Game I)
    (profile     : GameTheory.Profile (information game).behavioralSignature)
    (who         : P)
    (alternative : (information game).BehavioralPolicy who)
    {fuel        : ℕ}
    (enough      : depth game ≤ fuel)
    (history     : (execution game).History)
  :
    (information game).behavioralContinuationValue profile who alternative
      (fun final => utility game final who) ((information game).truncatedRunner fuel) history =
    (sub game history.state).value (strategy game (GameTheory.Profile.update profile who alternative)) who
  :=
    evaluatesAtNode game _ who _ fuel history rfl
      ((Nat.le_add_left _ _).trans ((deep game history.state history.trace).trans enough))

/-- A replacement that agrees with the profile away from one infoset gives our strategy away from it. -/
theorem
  strategy_update_of_ne
    (game        : Game I)
    (profile     : GameTheory.Profile (information game).behavioralSignature)
    {who         : P}
    (alternative : (information game).BehavioralPolicy who)
    {info        : I}
    (mine        : Info.player info = who)
    (agree       : ∀ state, state ≠ some ⟨info, mine⟩ → alternative state = profile who state)
    {node        : I}
    (apart       : Info.player node = who → node ≠ info)
  :
    strategy game (GameTheory.Profile.update profile who alternative) node = strategy game profile node
  :=
    by
    by_cases theirs : Info.player node = who
    · obtain rfl := theirs
      have same := agree (some ⟨node, rfl⟩) fun equal => apart rfl (congrArg Subtype.val (Option.some.inj equal))
      simp only [
        strategy,
        GameTheory.Profile.update_same,
        same
      ]
    · exact strategy_congr game node (GameTheory.Profile.update_of_ne profile alternative theirs)

/-- Under GameTheory's decision recall, no history after a move at an infoset decides at it again. -/
theorem
  not_at_of_historyReaches_moved
    {game    : Game I}
    (recalls : (information game).DecisionRecall)
    {who     : P}
    {info    : I}
    (mine    : Info.player info = who)
    (history : (execution game).History)
    {child   : Menu info → Game I}
    (here    : sub game history.state = Game.move info child)
    (a       : Menu info)
    {later   : (execution game).History}
    (reached : (execution game).HistoryReaches (moved game history here a) later)
  :
    ¬ At info (sub game later.state)
  :=
    by
    intro found
    have moves : Acts (sub game history.state) who := by
      rw [here]
      exact mine
    have first : At info (sub game history.state) := by
      rw [here]
      exact rfl
    exact recalls.infoOf_ne_after_step who (legal_move game history here a) (realized_move game history here a)
      moves reached.choose_spec
      (((infoOf_eq_some_iff game later ⟨info, mine⟩).mpr found).trans
        ((infoOf_eq_some_iff game history ⟨info, mine⟩).mpr first).symm)

end Bridge
