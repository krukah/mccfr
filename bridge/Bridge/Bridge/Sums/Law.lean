import Bridge.Bridge.Sums
import Bridge.Bridge.Sums.Roll
import Bridge.Bridge.Sums.Self
import Bridge.Bridge.Sums.Mine
import Bridge.Bridge.Sums.Them

namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

variable
  {game    : Game I}
  {profile : GameTheory.Profile (information game).behavioralSignature}
  {info    : I}
  {a       : Menu info}

/-- The histories below a node contribute our counterfactual value of the node. -/
theorem
  sums
    (game    : Game I)
    (profile : GameTheory.Profile (information game).behavioralSignature)
    (info    : I)
    (a       : Menu info)
    (who     : P)
    (node    : Game I)
  :
    Sums game profile info a who node
  :=
    Game.info_induction
      (motive := fun who node => Sums game profile info a who node)
      (leaf := sums_leaf)
      (roll := sums_roll)
      (self := sums_self)
      (mine := sums_mine)
      (them := sums_them)
      who
      node

/-- Our counterfactual value of an edge is the sum, over GameTheory's histories at the infoset, of counterfactual
reach times the value the edge leads to. -/
theorem
  sum_weight
    (game    : Game I)
    (profile : GameTheory.Profile (information game).behavioralSignature)
    (info    : I)
    (a       : Menu info)
  :
    ∑ history, weight game profile (Info.player info) info a history =
    game.counterfactual (strategy game profile) (Info.player info) 1 info a
  :=
    by
    have root := sums game profile info a (Info.player info) game rfl (execution game).initHistory rfl
    have unit :
        counterfactualReach game profile (Info.player info) (execution game).initHistory
          = 1 := rfl
    rw [
      unit,
      one_mul
    ] at root
    refine (Finset.sum_congr rfl fun history _ => ?_).trans root
    exact (Set.indicator_of_mem (s := Set.ofPred ((execution game).HistoryReaches (execution game).initHistory))
      ⟨_, GameTheory.Protocol.ExecutionProtocol.reachesWithin_from_init history⟩ _).symm

end Bridge
