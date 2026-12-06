import Bridge.Bridge.Step
namespace Bridge

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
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
    have unique    : ∀ player, Acts (sub game history.state) player → player = Info.player info := by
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
