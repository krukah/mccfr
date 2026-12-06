import Bridge.Bridge.Agrees
import Bridge.Bridge.Sums
import Bridge.Bridge.Value
import Bridge.Bridge.Deviate
import GameTheory.Analysis.Protocol.CounterfactualRegret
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
    evaluates game _ who _ fuel history rfl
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

/-- Under decision recall, a replacement at one infoset changes no value below its edges. -/
theorem
  value_update_child
    {game        : Game I}
    (recalls     : (information game).DecisionRecall)
    (profile     : GameTheory.Profile (information game).behavioralSignature)
    {who         : P}
    (alternative : (information game).BehavioralPolicy who)
    {info        : I}
    (mine        : Info.player info = who)
    (agree       : ∀ state, state ≠ some ⟨info, mine⟩ → alternative state = profile who state)
    (history     : (execution game).History)
    {child       : Menu info → Game I}
    (here        : sub game history.state = Game.move info child)
    (a           : Menu info)
  :
    (child a).value (strategy game (GameTheory.Profile.update profile who alternative)) who =
    (child a).value (strategy game profile) who
  :=
    agrees game _ _ who (child a) (moved game history here a) (sub_cons_move here a)
      fun later reached node below there =>
        strategy_update_of_ne game profile alternative mine agree fun _ same =>
          not_at_of_historyReaches_moved recalls mine history here a reached (by
            rw [there]
            exact same)

/-- At its infoset, our strategy of a replaced profile weighs an edge as the replacement does. -/
theorem
  density_strategy_update
    (game        : Game I)
    (profile     : GameTheory.Profile (information game).behavioralSignature)
    {who         : P}
    (alternative : (information game).BehavioralPolicy who)
    {info        : I}
    (mine        : Info.player info = who)
    (a           : Menu info)
  :
    (strategy game (GameTheory.Profile.update profile who alternative) info).density a =
    (alternative (some ⟨info, mine⟩) (choice game who ⟨info, mine⟩ a)).toReal
  :=
    by
    obtain rfl := mine
    rw [
      strategy,
      Simplex.density_mk,
      GameTheory.Profile.update_same
    ]

/-- At a history that decides at the infoset, counterfactual reach times GameTheory's continuation value is the
replacement's average of the edges' contributions. -/
theorem
  mul_behavioralContinuationValue
    {game        : Game I}
    (recalls     : (information game).DecisionRecall)
    (profile     : GameTheory.Profile (information game).behavioralSignature)
    {who         : P}
    (alternative : (information game).BehavioralPolicy who)
    {info        : I}
    (mine        : Info.player info = who)
    (agree       : ∀ state, state ≠ some ⟨info, mine⟩ → alternative state = profile who state)
    {fuel        : ℕ}
    (enough      : depth game ≤ fuel)
    (history     : (execution game).History)
    (found       : At info (sub game history.state))
  :
    counterfactualReach game profile who history *
    (information game).behavioralContinuationValue profile who alternative
      (fun final => utility game final who) ((information game).truncatedRunner fuel) history =
    ∑ a, (alternative (some ⟨info, mine⟩) (choice game who ⟨info, mine⟩ a)).toReal *
      weight game profile who info a history
  :=
    by
    obtain ⟨child, there⟩ := exists_move_of_at (sub game history.state) found
    rw [
      behavioralContinuationValue_truncatedRunner game profile who alternative enough,
      there
    ]
    simp only [
      Game.value,
      Finset.mul_sum
    ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [
      weight_of_at there,
      value_update_child recalls profile alternative mine agree history there a,
      density_strategy_update game profile alternative mine a
    ]
    ring

/-- Away from the infoset, no edge's contribution is anything. -/
theorem
  sum_mul_weight_of_not_at
    {game    : Game I}
    (profile : GameTheory.Profile (information game).behavioralSignature)
    (who     : P)
    (info    : I)
    (scale   : Menu info → ℝ)
    {history : (execution game).History}
    (away    : ¬ At info (sub game history.state))
  :
    ∑ a, scale a * weight game profile who info a history = 0
  :=
    Finset.sum_eq_zero fun a _ => by
      rw [
        weight_of_not_at away,
        mul_zero
      ]

end Bridge
