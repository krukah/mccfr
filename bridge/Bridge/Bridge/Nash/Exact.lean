import Bridge.Bridge.Nash

namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

/-- GameTheory's `IsεNash` implies our `IsNash` at `ε` per player. -/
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
    totalDeviationGain_le_of_isεNash extensive.game profile enough nash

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
