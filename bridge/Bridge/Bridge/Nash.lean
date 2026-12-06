import Bridge.Bridge.Deviate
import Bridge.Bridge.Gain
import Bridge.Bridge.Value
import GameTheory.Core.Approximate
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

/-- Our `IsNash` implies GameTheory's `IsεNash` at the same `ε`: one player deviating is one family of deviations. -/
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
    by
    refine (isεNash_iff_value extensive.game epsilon profile enough).mpr fun who replacement => ?_
    have total := nash (Function.update (fun _ => strategy extensive.game profile) who
      (strategy extensive.game (GameTheory.Profile.update profile who replacement)))
    rw [
      Extensive.gains,
      Finset.sum_eq_single who
        (fun other _ apart => by
          rw [
            Function.update_of_ne apart,
            gain_self
          ])
        (fun absent => absurd (Finset.mem_univ who) absent),
      Function.update_self,
      Extensive.gain,
      ← strategy_update
    ] at total
    linarith

/-- GameTheory's `IsεNash` implies our `IsNash` at `ε` per player: ours sums the players' gains, theirs bounds
each. -/
theorem
  isNash_of_isεNash
    (extensive : Extensive I)
    {epsilon   : ℝ}
    (profile   : GameTheory.Profile (information extensive.game).behavioralSignature)
    {horizon   : ℕ}
    (enough    : depth extensive.game ≤ horizon)
    (nash      : GameTheory.IsεNash
      ((compile extensive.game).information.toBehavioralGameForm horizon)
      (utility extensive.game)
      epsilon
      profile)
  :
    extensive.IsNash (Fintype.card P * epsilon) (strategy extensive.game profile)
  :=
    by
    have each := (isεNash_iff_value extensive.game epsilon profile enough).mp nash
    intro comparators
    refine (Finset.sum_le_sum fun player _ => ?_).trans_eq (by simp : ∑ _ : P, epsilon = Fintype.card P * epsilon)
    rw [
      Extensive.gain,
      splice_strategy
    ]
    linarith [each player (behavioral extensive.game (comparators player) player)]

/-- Exact Nash agrees: our `IsNash 0` of a strategy is GameTheory's `IsNash`, under expected-utility preference, of
its behavioral profile in the compiled game's behavioral form. -/
theorem
  isNash_compile_iff
    (extensive : Extensive I)
    (strategy  : Strategy I)
    {horizon   : ℕ}
    (enough    : depth extensive.game ≤ horizon)
  :
    extensive.IsNash 0 strategy ↔
    GameTheory.IsNash
      ((compile extensive.game).information.toBehavioralGameForm horizon)
      (GameTheory.euPreference (utility extensive.game))
      (behavioral extensive.game strategy)
  :=
    by
    rw [GameTheory.isNash_iff_isεNash_zero]
    refine ⟨fun nash => isεNash_of_isNash extensive _ enough ?_, fun nash => ?_⟩
    · rw [strategy_behavioral]
      exact nash
    · have ours := isNash_of_isεNash extensive _ enough nash
      rw [
        strategy_behavioral,
        mul_zero
      ] at ours
      exact ours

end Bridge
