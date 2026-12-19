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

end Bridge
