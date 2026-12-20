import Bridge.Bridge.Deviate
import Bridge.Bridge.DeviationGain
import Bridge.Bridge.EvaluatesAtNode
import Bridge.Bridge.EvaluatesAtNode.Law
import GameTheory.Core.Approximate
namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

/-- Every law over histories has an integrable utility: the game's ceiling bounds it. -/
theorem
  utilityIntegrable
    (game   : Game I)
    (player : P)
    (law    : PMF (execution game).History)
  :
    GameTheory.UtilityIntegrable (utility game) player law
  :=
    GameTheory.Math.Probability.payoffIntegrable_of_bounded law _ fun history => abs_utility_le game history player

/-- GameTheory's `ε`-Nash on the compiled game, in our values: no unilateral replacement gains its player more
than `ε`. -/
theorem
  isεNash_iff_value
    (game    : Game I)
    (epsilon : ℝ)
    (profile : GameTheory.Profile (information game).behavioralSignature)
    {horizon : ℕ}
    (enough  : depth game ≤ horizon)
  :
    GameTheory.IsεNash ((compile game).information.toBehavioralGameForm horizon) (utility game) epsilon profile ↔
    ∀ who replacement,
    game.value (strategy game (GameTheory.Profile.update profile who replacement)) who ≤
    game.value (strategy game profile) who + epsilon
  :=
    by
    rw [
      GameTheory.IsεNash,
      GameTheory.isNash_iff
    ]
    refine forall_congr' fun who => forall_congr' fun replacement => ?_
    rw [
      GameTheory.euPreferenceWithin_iff _ _ _ _ _ (utilityIntegrable game who _) (utilityIntegrable game who _),
      ← expectedUtility_runBehavioral game profile who enough,
      ← expectedUtility_runBehavioral game _ who enough
    ]

/-- If no family of deviations gains the players more than `ε` in total, GameTheory's `IsεNash` holds at `ε`: one
player deviating is one family. -/
theorem
  isεNash_of_forall_totalDeviationGain_le
    (game    : Game I)
    {epsilon : ℝ}
    (profile : GameTheory.Profile (information game).behavioralSignature)
    {horizon : ℕ}
    (enough  : depth game ≤ horizon)
    (nash    : ∀ comparators, totalDeviationGain game comparators (strategy game profile) ≤ epsilon)
  :
    GameTheory.IsεNash ((compile game).information.toBehavioralGameForm horizon) (utility game) epsilon profile
  :=
    by
    refine (isεNash_iff_value game epsilon profile enough).mpr fun who replacement => ?_
    have total := nash (Function.update (fun _ => strategy game profile) who
      (strategy game (GameTheory.Profile.update profile who replacement)))
    rw [
      totalDeviationGain_update,
      ← strategy_update
    ] at total
    linarith

/-- GameTheory's `IsεNash` bounds every family of deviations by `ε` per player: ours sums the players' gains, theirs
bounds each. -/
theorem
  totalDeviationGain_le_of_isεNash
    (game        : Game I)
    {epsilon     : ℝ}
    (profile     : GameTheory.Profile (information game).behavioralSignature)
    {horizon     : ℕ}
    (enough      : depth game ≤ horizon)
    (nash        : GameTheory.IsεNash
      ((compile game).information.toBehavioralGameForm horizon)
      (utility game)
      epsilon
      profile)
    (comparators : P → Strategy I)
  :
    totalDeviationGain game comparators (strategy game profile) ≤ Fintype.card P * epsilon
  :=
    by
    have each := (isεNash_iff_value game epsilon profile enough).mp nash
    refine (Finset.sum_le_sum fun player _ => ?_).trans_eq (by simp : ∑ _ : P, epsilon = Fintype.card P * epsilon)
    rw [splice_strategy]
    linarith [each player (behavioral game (comparators player) player)]

/-- Our `IsNash` implies GameTheory's `IsεNash` at the same `ε`. -/
theorem
  isεNash_of_isNash
    (extensive : Extensive I)
    {epsilon   : ℝ}
    (profile   : GameTheory.Profile (information extensive.game).behavioralSignature)
    {horizon   : ℕ}
    (enough    : depth extensive.game ≤ horizon)
    (nash      : extensive.IsNash epsilon (strategy extensive.game profile))
  :
    GameTheory.IsεNash
      ((compile extensive.game).information.toBehavioralGameForm horizon)
      (utility extensive.game)
      epsilon
      profile
  :=
    isεNash_of_forall_totalDeviationGain_le extensive.game profile enough nash

end Bridge
