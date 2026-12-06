import Bridge.Bridge.Counterfactual
import Bridge.Bridge.Cfr
import Bridge.Bridge.Pruned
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

/-- Our regret decomposition for a replacement at one infoset: its value gain is its own reach of the infoset
times its advantage there on our counterfactual values. -/
theorem
  reach_mul_advantage
    [Finite I]
    [DecidableEq I]
    (game        : Game I)
    (recalls     : (compile game).information.DecisionRecall)
    (profile     : GameTheory.Profile (information game).behavioralSignature)
    {who         : P}
    (alternative : (information game).BehavioralPolicy who)
    {info        : I}
    (mine        : Info.player info = who)
    (agree       : ∀ state, state ≠ some ⟨info, mine⟩ → alternative state = profile who state)
  :
    (strategy game (GameTheory.Profile.update profile who alternative)).reach (past game info) *
    (((strategy game (GameTheory.Profile.update profile who alternative)) info).density -
     ((strategy game                                    profile) info).density) ⬝ᵥ
    game.counterfactual (strategy game profile) who 1 info =
    game.value
      ((strategy game (GameTheory.Profile.update profile who alternative)).splice (strategy game profile) who) who -
    game.value (strategy game profile) who
  :=
    by
    have finite := Fintype.ofFinite I
    have ours := Game.decomposes (strategy game (GameTheory.Profile.update profile who alternative))
      (strategy game profile) who (past game) (prune game) (fun _ => []) 1 (extensive game recalls).recalled
    rw [
      Strategy.advantage_apply,
      Finset.sum_eq_single info
        (fun other _ distinct => by
          rw [
            strategy_update_of_ne game profile alternative mine agree fun _ => distinct,
            sub_self,
            zero_dotProduct,
            mul_zero
          ])
        (fun absent => absurd (Finset.mem_univ info) absent),
      Strategy.reach_nil,
      value_prune,
      value_prune,
      counterfactual_prune,
      one_mul,
      one_mul
    ] at ours
    exact ours

/-- Regret decomposition agrees: on the compiled game with decision recall, GameTheory's root gain of a replacement
at one infoset is the replacement's own reach of the infoset times GameTheory's `counterfactualRegret` there: their
single-site decomposition, at any infoset, as an instance of ours. -/
theorem
  decomposes_compile
    [Finite I]
    (game        : Game I)
    (recalls     : (compile game).information.DecisionRecall)
    (profile     : GameTheory.Profile (information game).behavioralSignature)
    {who         : P}
    (site        : (information game).InformationSite who)
    {info        : I}
    (mine        : Info.player info = who)
    (here        : site.1 = some ⟨info, mine⟩)
    (alternative : (information game).BehavioralPolicy who)
    (agree       : ∀ state, state ≠ some ⟨info, mine⟩ → alternative state = profile who state)
    {fuel        : ℕ}
    (enough      : depth game ≤ fuel)
  :
    GameTheory.expectedUtility (utility game) who
      (((compile game).information.toBehavioralGameForm fuel).play
        (GameTheory.Profile.update profile who alternative)) -
    GameTheory.expectedUtility (utility game) who
      (((compile game).information.toBehavioralGameForm fuel).play profile) =
    (strategy game (GameTheory.Profile.update profile who alternative)).reach (past game info) *
    (information game).counterfactualRegret profile who site
      (fun final => utility game final who) ((information game).truncatedRunner fuel) alternative
  :=
    by
    classical
    rw [
        expectedUtility_update_sub game profile who alternative enough,
      ← reach_mul_advantage game recalls profile alternative mine agree,
        counterfactualRegret_compile recalls profile site mine here alternative agree enough
    ]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by
      rw [
        Pi.sub_apply,
        density_strategy_update game profile alternative mine a,
        density_strategy game profile mine a
      ])

end Bridge
