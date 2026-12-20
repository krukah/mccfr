import Bridge.Bridge.Regret

namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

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
    agreesAtNode game _ _ who (child a) (moved game history here a) (sub_cons_move here a)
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

end Bridge
