import Bridge.Bridge.Exploit
import Bridge.Bridge.PaysAtNode
import Bridge.Bridge.OwnPlay
import Bridge.Bridge.OwnPlay.RemembersAtNode
namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

/-- A game GameTheory sees recall in, as ours: the cut tree, each infoset's past read off GameTheory's record. -/
noncomputable def
  extensive
    (game    : Game I)
    (recalls : (compile game).information.DecisionRecall)
  :
    Extensive I
  where
    game     := cutZeroOdds game
    past     := past game
    recalled := remembersAtNode recalls game (execution game).initHistory rfl

/-- Deviations gain the same in the cut tree as in the game. -/
theorem
  totalDeviationGain_extensive
    (game        : Game I)
    (recalls     : (compile game).information.DecisionRecall)
    (comparators : P → Strategy I)
    (strategy    : Strategy I)
  :
    (extensive game recalls).totalDeviationGain comparators strategy = totalDeviationGain game comparators strategy
  :=
    by
    simp only [
      Extensive.totalDeviationGain,
      Extensive.deviationGain,
      totalDeviationGain,
      extensive,
      value_cutZeroOdds
    ]

/-- Vanilla CFR on a compiled game: the average strategy after `epochs`, as GameTheory's behavioral profile. -/
noncomputable def
  cfrVanilla
    (game    : Game I)
    (recalls : (compile game).information.DecisionRecall)
    (epochs  : ℕ)
  :
    GameTheory.Profile (information game).behavioralSignature
  :=
    behavioral game ((extensive game recalls).cfrVanilla epochs).averageStrategy

/-- MCCFR with external sampling on a compiled game: the law of the average strategy after `epochs`, over
GameTheory's behavioral profiles. -/
noncomputable def
  mccfrExternal
    (game    : Game I)
    (recalls : (compile game).information.DecisionRecall)
    (epochs  : ℕ)
  :
    PMF (GameTheory.Profile (information game).behavioralSignature)
  :=
    (pmf ((extensive game recalls).mccfrExternal epochs)).map fun memory => behavioral game memory.averageStrategy

/-- An expectation over MCCFR's law of profiles is our mean over its memories. -/
theorem
  expect_mccfrExternal
    (game    : Game I)
    (recalls : (compile game).information.DecisionRecall)
    (epochs  : ℕ)
    (measure : GameTheory.Profile (information game).behavioralSignature → ℝ)
  :
    GameTheory.Math.Probability.expect (mccfrExternal game recalls epochs) measure =
    ((extensive game recalls).mccfrExternal epochs).mean fun memory => measure (behavioral game memory.averageStrategy)
  :=
    by
    rw [
      mccfrExternal,
      GameTheory.Math.Probability.expect_map,
      expect_pmf
    ]
    exact rfl

/-- GameTheory's zero-sum utility makes the cut game zero-sum. -/
theorem
  zerosum_extensive
    (game    : Game I)
    (recalls : (compile game).information.DecisionRecall)
    (zerosum : ∀ history : (compile game).History, ∑ who, utility game history who = 0)
  :
    (extensive game recalls).game.Zerosum
  :=
    leaves_cutZeroOdds game _ Finset.sum_const_zero zerosum

/-- GameTheory's bounded utility bounds the cut game. -/
theorem
  bounded_extensive
    (game    : Game I)
    (recalls : (compile game).information.DecisionRecall)
    (heads   : Fintype.card P = 2)
    {bound   : ℝ}
    (bounded : ∀ (history : (compile game).History) who, |utility game history who| ≤ bound)
  :
    (extensive game recalls).game.Bounded bound
  :=
    by
    obtain ⟨player⟩ := Fintype.card_pos_iff.mp (heads ▸ Nat.zero_lt_two)
    have semipos := (abs_nonneg _).trans (bounded (execution game).initHistory player)
    exact leaves_cutZeroOdds game _ (fun _ => abs_zero.trans_le semipos) bounded

/-- Our exploitability in the cut tree is GameTheory's saddle gap on the compiled game. -/
theorem
  exploit_extensive
    (game     : Game I)
    (recalls  : (compile game).information.DecisionRecall)
    (strategy : Strategy I)
    {horizon  : ℕ}
    (enough   : depth game ≤ horizon)
  :
    (extensive game recalls).exploit strategy =
    ⨆ replacements : GameTheory.Profile (information game).behavioralSignature,
    ∑ who,
    (GameTheory.expectedUtility (utility game) who
      (((compile game).information.toBehavioralGameForm horizon).play
        (GameTheory.Profile.update (behavioral game strategy) who (replacements who))) -
     GameTheory.expectedUtility (utility game) who
      (((compile game).information.toBehavioralGameForm horizon).play (behavioral game strategy)))
  :=
    by
    rw [
      ← iSup_totalDeviationGain game (behavioral game strategy) enough,
        strategy_behavioral
    ]
    exact congrArg iSup (funext fun comparators => totalDeviationGain_extensive game recalls comparators strategy)

end Bridge
