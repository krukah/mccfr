import Bridge.Bridge.Behavioral
import Bridge.Bridge.Utility
import GameTheory.Math.Probability.ExpectationBind
import GameTheory.Math.Probability.ExpectationMap
namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

/-- At a chance node, a step draws the edge by the odds. -/
theorem
  step_roll
    (game  : Game I)
    {path  : List E}
    {odds  : Simplex E}
    {child : E → Game I}
    (here  : sub game path = Game.roll odds child)
    (joint : { joint : P → Option E // (execution game).Legal path joint })
  :
    (execution game).step path joint = (pmf odds).map fun e => e :: path
  :=
    by
    simp only [
      here,
      step
    ]

/-- At a decision node, a step follows the mover's edge. -/
theorem
  step_move
    (game   : Game I)
    {path   : List E}
    {info   : I}
    {child  : Menu info → Game I}
    (here   : sub game path = Game.move info child)
    (joint  : { joint : P → Option E // (execution game).Legal path joint })
    {a      : E}
    (chosen : joint.1 (Info.player info) = some a)
  :
    (execution game).step path joint = PMF.pure (a :: path)
  :=
    by
    simp only [
      here,
      step,
      chosen
    ]

end Bridge
