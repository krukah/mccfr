import Bridge.Bridge.Cfr
import Bridge.Bridge.Summed
namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]
  [Fintype I]

/-- Vanilla CFR converges on GameTheory's extensive-form games [Zinkevich et al. 2007]: in a two-player zero-sum
game with decision recall and utilities within `bound`, the average strategy after `epochs` of CFR is an `ε`-Nash
equilibrium of the behavioral form, with `ε` the infosets' Blackwell bounds over `epochs`. -/
theorem
  isNash_cfrVanilla
    (game    : Game I)
    (recalls : (compile game).information.DecisionRecall)
    (heads   : Fintype.card P = 2)
    (zerosum : ∀ history : (compile game).History, ∑ who, utility game history who = 0)
    {bound   : ℝ}
    (bounded : ∀ (history : (compile game).History) who, |utility game history who| ≤ bound)
    (epochs  : ℕ)
    [NeZero epochs]
    {horizon : ℕ}
    (enough  : depth game ≤ horizon)
  :
    GameTheory.IsεNash
      ((compile game).information.toBehavioralGameForm horizon)
      (utility game)
      ((∑ info : I, 2 * bound * √((Info.menu info).card * epochs)) / epochs)
      (cfrVanilla game recalls epochs)
  :=
    by
    have nash := Extensive.isNash_averageStrategy (extensive game recalls) heads
      (zerosum_extensive game recalls zerosum) (bounded_extensive game recalls heads bounded) epochs
    refine isεNash_of_forall_totalDeviationGain_le game _ enough fun comparators => ?_
    rw [
      ← sum_blackwell,
        cfrVanilla,
        strategy_behavioral,
      ← totalDeviationGain_extensive game recalls
    ]
    exact nash comparators

/-- MCCFR with external sampling converges on GameTheory's extensive-form games [Lanctot et al. 2009]: in a
two-player zero-sum game with decision recall and utilities within `bound`, the expected saddle gap of the average
strategy after `epochs`, the most one replacement per player gains the players in total, shrinks like the root of
the epochs over the epochs. -/
theorem
  mean_exploit_mccfrExternal
    (game    : Game I)
    (recalls : (compile game).information.DecisionRecall)
    (heads   : Fintype.card P = 2)
    (zerosum : ∀ history : (compile game).History, ∑ who, utility game history who = 0)
    {bound   : ℝ}
    (bounded : ∀ (history : (compile game).History) who, |utility game history who| ≤ bound)
    (epochs  : ℕ)
    [NeZero epochs]
    {horizon : ℕ}
    (enough  : depth game ≤ horizon)
  :
    GameTheory.Math.Probability.expect (mccfrExternal game recalls epochs)
      (fun profile =>
        ⨆ replacements : GameTheory.Profile (information game).behavioralSignature,
        ∑ who,
        (GameTheory.expectedUtility (utility game) who
          (((compile game).information.toBehavioralGameForm horizon).play
            (GameTheory.Profile.update profile who (replacements who))) -
         GameTheory.expectedUtility (utility game) who
          (((compile game).information.toBehavioralGameForm horizon).play profile))) ≤
    (∑ info : I, (2 * bound * √((Info.menu info).card * epochs) + (Info.menu info).card * (4 * bound * √epochs))) /
    epochs
  :=
    by
    have mean := Extensive.mean_exploit_le (extensive game recalls) heads
      (zerosum_extensive game recalls zerosum) (bounded_extensive game recalls heads bounded) epochs
    rw [
        expect_mccfrExternal,
      ← sum_rate
    ]
    exact (congrArg (fun measure => ((extensive game recalls).mccfrExternal epochs).mean measure)
      (funext fun memory => (exploit_extensive game recalls memory.averageStrategy enough).symm)).trans_le mean

end Bridge
