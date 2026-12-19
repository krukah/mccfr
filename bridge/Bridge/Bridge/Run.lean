import Bridge.Bridge.Step
namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

/-- A local law at a mover's information state averages over its infoset's menu. -/
theorem
  expect_policy
    (game    : Game I)
    {player  : P}
    (policy  : (information game).BehavioralPolicy player)
    {state   : (information game).InfoState player}
    {info    : { info : I // Info.player info = player }}
    (seen    : state = some info)
    (measure : (information game).Choice player state → ℝ)
    (value   : Menu info.1 → ℝ)
    (agrees  : ∀ a chosen, chosen.1 = some a.1 → measure chosen = value a)
  :
    GameTheory.Math.Probability.expect (policy state) measure =
    ∑ a, (policy (some info) (choice game player info a)).toReal * value a
  :=
    by
    obtain rfl := seen
    rw [
      GameTheory.Math.Probability.expect,
      tsum_choice
    ]
    exact Finset.sum_congr rfl fun a _ => by
      rw [agrees a _ rfl]

/-- At a decision node, the mover sees its infoset. -/
theorem
  infoOf_move
    (game    : Game I)
    (history : (execution game).History)
    {info    : I}
    {child   : Menu info → Game I}
    (here    : sub game history.state = Game.move info child)
  :
    (information game).infoOf (Info.player info) history.trace = some ⟨info, rfl⟩
  :=
    by
    rw [
      infoOf_signals,
      here
    ]
    simp only [
      view,
      ↓reduceDIte
    ]

end Bridge
