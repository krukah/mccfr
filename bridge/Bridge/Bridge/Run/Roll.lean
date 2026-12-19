import Bridge.Bridge.Run
import Bridge.Bridge.Step.Succ

namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

/-- A run from a chance node is worth the odds' average of what its edges lead to. -/
theorem
  expect_runBehavioralFrom_roll
    (game    : Game I)
    (profile : GameTheory.Profile (information game).behavioralSignature)
    {measure : (execution game).History → ℝ}
    {bound   : ℝ}
    (bounded : ∀ history, |measure history| ≤ bound)
    (value   : List E → ℝ)
    (fuel    : ℕ)
    (history : (execution game).History)
    {odds    : Simplex E}
    {child   : E → Game I}
    (here    : sub game history.state = Game.roll odds child)
    (below   :
      ∀ (draw     : { joint : P → Option E // (execution game).Legal history.state joint })
        (target   : List E)
        (realized : target ∈ ((execution game).step history.state draw).support),
      GameTheory.Math.Probability.expect
        ((information game).runBehavioralFrom profile fuel (history.extend draw.2 realized))
        measure =
      value target)
  :
    GameTheory.Math.Probability.expect ((information game).runBehavioralFrom profile (fuel + 1) history) measure =
    ∑ e, odds.density e * value (e :: history.state)
  :=
    by
    have continues : ¬ Stops (sub game history.state) := by
      rw [here]
      exact not_false
    have idle      : ∀ player, ¬ Acts (sub game history.state) player := by
      rw [here]
      exact fun _ => not_false
    rw [
      expect_runBehavioralFrom_succ game profile bounded value fuel history continues below,
      (information game).behavioralJoint_eq_pure_of_no_active profile history.trace continues idle,
      GameTheory.Math.Probability.expect_pure,
      step_roll game here,
      GameTheory.Math.Probability.expect_map,
      expect_pmf_eq_sum
    ]
    exact rfl

end Bridge
