import Bridge.Bridge.Step.Move
import Bridge.Bridge.Step.Roll
import Bridge.Bridge.Run
import Bridge.Bridge.Run.Move
import Bridge.Bridge.Run.Roll
import Bridge.Bridge.Depth
import GameTheory.Core.ExpectedUtility
namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

/-- From any history that reached `node`, a long enough run is worth to `player` the node's value. -/
def
  EvaluatesAtNode
    (game    : Game I)
    (profile : GameTheory.Profile (information game).behavioralSignature)
    (player  : P)
    (node    : Game I)
  :
    Prop
  :=
    ∀ fuel history,
    sub game history.state = node →
    depth node ≤ fuel →
    GameTheory.Math.Probability.expect
      ((information game).runBehavioralFrom profile fuel history)
      (fun final => utility game final player) =
    node.value (strategy game profile) player

variable
  {game    : Game I}
  {profile : GameTheory.Profile (information game).behavioralSignature}
  {player  : P}

theorem
  evaluatesAtNode_leaf
    (reward : P → ℝ)
  :
    EvaluatesAtNode game profile player (Game.leaf reward)
  :=
    by
    intro fuel history here _
    have stopped : Stops (sub game history.state) := by
      rw [here]
      exact trivial
    rw [
      (information game).runBehavioralFrom_of_terminal profile fuel stopped,
      GameTheory.Math.Probability.expect_pure,
      utility,
      here
    ]
    exact rfl

end Bridge
