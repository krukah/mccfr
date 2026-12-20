import Bridge.Bridge.SumsAtNode
import Bridge.Bridge.SumsAtNode.Roll
import Bridge.Bridge.SumsAtNode.Self
import Bridge.Bridge.SumsAtNode.Mine
import Bridge.Bridge.SumsAtNode.Them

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
  sumsAtNode
    (game    : Game I)
    (profile : GameTheory.Profile (information game).behavioralSignature)
    (info    : I)
    (a       : Menu info)
    (who     : P)
    (node    : Game I)
  :
    SumsAtNode game profile info a who node
  :=
    Game.info_induction
      (motive := fun who node => SumsAtNode game profile info a who node)
      (leaf := sumsAtNode_leaf)
      (roll := sumsAtNode_roll)
      (self := sumsAtNode_self)
      (mine := sumsAtNode_mine)
      (them := sumsAtNode_them)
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
    have root := sumsAtNode game profile info a (Info.player info) game rfl (execution game).initHistory rfl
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
