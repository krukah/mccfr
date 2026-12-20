import Bridge.Bridge.EvaluatesAtNode
import Bridge.Bridge.EvaluatesAtNode.Roll
import Bridge.Bridge.EvaluatesAtNode.Move

namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

variable
  {game    : Game I}
  {profile : GameTheory.Profile (information game).behavioralSignature}
  {player  : P}

/-- A long enough run from a node is worth the node's value, whatever history led there. -/
theorem
  evaluatesAtNode
    (game    : Game I)
    (profile : GameTheory.Profile (information game).behavioralSignature)
    (player  : P)
    (node    : Game I)
  :
    EvaluatesAtNode game profile player node
  :=
    by
    induction node with
    | leaf reward =>
      exact evaluatesAtNode_leaf reward
    | roll odds child previous =>
      exact evaluatesAtNode_roll odds child previous
    | move info child previous =>
      exact evaluatesAtNode_move info child previous

/-- GameTheory's expected utility of a behavioral profile is our value of the profile read as a strategy. -/
theorem
  expectedUtility_runBehavioral
    (game    : Game I)
    (profile : GameTheory.Profile (information game).behavioralSignature)
    (player  : P)
    {horizon : ℕ}
    (enough  : depth game ≤ horizon)
  :
    GameTheory.expectedUtility (utility game) player ((compile game).information.runBehavioral profile horizon) =
    game.value (strategy game profile) player
  :=
    evaluatesAtNode game profile player game horizon (execution game).initHistory rfl enough

/-- Our value of a strategy is GameTheory's expected utility of it on the compiled game. -/
theorem
  eu_compile
    (game     : Game I)
    (strategy : Strategy I)
    (player   : P)
    {horizon  : ℕ}
    (enough   : depth game ≤ horizon)
  :
    GameTheory.expectedUtility (utility game) player
      ((compile game).information.runBehavioral (behavioral game strategy) horizon) =
    game.value strategy player
  :=
    by
    rw [
      expectedUtility_runBehavioral game (behavioral game strategy) player enough,
      strategy_behavioral
    ]

end Bridge
