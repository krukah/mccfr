import Bridge.Bridge.Nash
import Bridge.Bridge.Nash.Exact
import Bridge.Bridge.Recalled
import Bridge.Bridge.Recalled.Law
namespace Bridge.Kuhn

/-- Kuhn poker is over within four steps: the deal, then at most three decisions. -/
theorem
  depth_game
  :
    depth Example.Kuhn.game ≤ 4
  :=
    by
    decide

/-- Kuhn poker compiles to a GameTheory extensive-form game, and on it both libraries' Nash predicates agree. -/
theorem
  isNash_iff
    (strategy : Strategy Example.Kuhn.Spot)
  :
    Example.Kuhn.extensive.IsNash 0 strategy ↔
    GameTheory.IsNash
      ((compile Example.Kuhn.game).information.toBehavioralGameForm 4)
      (GameTheory.euPreference (utility Example.Kuhn.game))
      (behavioral Example.Kuhn.game strategy)
  :=
    isNash_compile_iff Example.Kuhn.extensive strategy depth_game

/-- Kuhn poker's perfect recall is GameTheory's decision recall of the compiled game. -/
theorem
  decisionRecall
  :
    (compile Example.Kuhn.game).information.DecisionRecall
  :=
    decisionRecall_compile Example.Kuhn.extensive

end Bridge.Kuhn
