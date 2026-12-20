import Bridge.Bridge.Reach.Moved
import Bridge.Bridge.Fiber
import Bridge.Bridge.Fiber.Below
import Bridge.Bridge.Fiber.Weight
namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

/-- From any history that reached `node`, the histories below contribute our counterfactual value of the node,
scaled by the history's counterfactual reach. -/
def
  SumsAtNode
    (game    : Game I)
    (profile : GameTheory.Profile (information game).behavioralSignature)
    (info    : I)
    (a       : Menu info)
    (who     : P)
    (node    : Game I)
  :
    Prop
  :=
    Info.player info = who →
    ∀ history : (execution game).History,
    sub game history.state = node →
    below game profile who info a history =
    counterfactualReach game profile who history *
    node.counterfactual (strategy game profile) who 1 info a

variable
  {game    : Game I}
  {profile : GameTheory.Profile (information game).behavioralSignature}
  {info    : I}
  {a       : Menu info}

theorem
  sumsAtNode_leaf
    {who    : P}
    (reward : P → ℝ)
  :
    SumsAtNode game profile info a who (Game.leaf reward)
  :=
    by
    intro _ history here
    have stopped : Stops (sub game history.state) := by
      rw [here]
      exact trivial
    have away    : ¬ At info (sub game history.state) := by
      rw [here]
      exact not_false
    rw [
      below_leaf stopped,
      weight_of_not_at away
    ]
    simp [Game.gather]

/-- A chance edge of zero odds contributes nothing. -/
theorem
  mul_ne_zero_right_of_cut
    (game    : Game I)
    (profile : GameTheory.Profile (information game).behavioralSignature)
    (info    : I)
    (a       : Menu info)
    (who     : P)
    (history : (execution game).History)
    (odds    : Simplex E)
    (child   : E → Game I)
    (e       : E)
    (nonzero :
      counterfactualReach game profile who history *
      (child e).counterfactual (strategy game profile) who (1 * odds.density e) info a ≠ 0)
  :
    odds.density e ≠ 0
  :=
    by
    intro cut
    rw [
      (child e).scales (strategy game profile) (odds.density e) who 1,
      cut
    ] at nonzero
    simp at nonzero

end Bridge
