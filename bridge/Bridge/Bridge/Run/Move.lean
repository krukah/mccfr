import Bridge.Bridge.Run
import Bridge.Bridge.Step.Succ

namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

/-- A run from a decision node is worth the mover's average of what its edges lead to. -/
theorem
  expect_runBehavioralFrom_move
    (game    : Game I)
    (profile : GameTheory.Profile (information game).behavioralSignature)
    {measure : (execution game).History → ℝ}
    {bound   : ℝ}
    (bounded : ∀ history, |measure history| ≤ bound)
    (value   : List E → ℝ)
    (fuel    : ℕ)
    (history : (execution game).History)
    {info    : I}
    {child   : Menu info → Game I}
    (here    : sub game history.state = Game.move info child)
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
    ∑ a : Menu info, (strategy game profile info).density a * value (a.1 :: history.state)
  :=
    by
    have continues : ¬ Stops (sub game history.state) := by
      rw [here]
      exact not_false
    have unique    :
        ∀ player, Acts (sub game history.state) player → player = Info.player info := by
      rw [here]
      exact fun _ acts => acts.symm
    rw [
      expect_runBehavioralFrom_succ game profile bounded value fuel history continues below,
      (information game).behavioralJoint_eq_map_of_at_most_one_active profile history.trace continues _ unique,
      GameTheory.Math.Probability.expect_map
    ]
    refine (expect_policy game (profile (Info.player info)) (infoOf_move game history here) _
      (fun a => value (a.1 :: history.state)) fun a chosen picked => ?_).trans (Finset.sum_congr rfl fun a _ => ?_)
    · simp only [
        Function.comp,
        here,
        step,
        GameTheory.Protocol.ExecutionProtocol.singletonJoint_self,
        picked,
        GameTheory.Math.Probability.expect_pure
      ]
    · rw [
        strategy,
        Simplex.density_mk
      ]

end Bridge
