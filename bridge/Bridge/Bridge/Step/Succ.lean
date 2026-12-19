import Bridge.Bridge.Step

namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

/-- One step of behavioral play: draw the joint action, step, and take what the rest of the run is worth. -/
theorem
  expect_runBehavioralFrom_succ
    (game      : Game I)
    (profile   : GameTheory.Profile (information game).behavioralSignature)
    {measure   : (execution game).History → ℝ}
    {bound     : ℝ}
    (bounded   : ∀ history, |measure history| ≤ bound)
    (value     : List E → ℝ)
    (fuel      : ℕ)
    (history   : (execution game).History)
    (continues : ¬ Stops (sub game history.state))
    (below     :
      ∀ (draw     : { joint : P → Option E // (execution game).Legal history.state joint })
        (target   : List E)
        (realized : target ∈ ((execution game).step history.state draw).support),
      GameTheory.Math.Probability.expect
        ((information game).runBehavioralFrom profile fuel (history.extend draw.2 realized))
        measure =
      value target)
  :
    GameTheory.Math.Probability.expect ((information game).runBehavioralFrom profile (fuel + 1) history) measure =
    GameTheory.Math.Probability.expect ((information game).behavioralJoint profile history.trace continues)
      fun draw => GameTheory.Math.Probability.expect ((execution game).step history.state draw) value
  :=
    by
    rw [
      (information game).runBehavioralFrom_succ_of_not_terminal profile fuel continues,
      GameTheory.Math.Probability.expect_bind_tower _ _ _
        (GameTheory.Math.Probability.payoffIntegrable_of_bounded _ _ bounded)
    ]
    exact congrArg _ (funext fun draw =>
      GameTheory.Math.Probability.expect_bindOnSupport_tower_on_support _ _ _
        (GameTheory.Math.Probability.payoffIntegrable_of_bounded _ _ bounded)
        value
        fun target realized => (below draw target realized).symm)

end Bridge
