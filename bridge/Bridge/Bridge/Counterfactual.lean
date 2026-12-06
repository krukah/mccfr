import Bridge.Bridge.Regret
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
  [DecidableEq I]

/-- GameTheory's counterfactual continuation value of a replacement at one infoset is the replacement's average of
our counterfactual values of the infoset's edges. -/
theorem
  counterfactualContinuationValue_compile
    {game        : Game I}
    (recalls     : (information game).DecisionRecall)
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
    (information game).counterfactualContinuationValue profile who site alternative
      (fun final => utility game final who) ((information game).truncatedRunner fuel) =
    ∑ a, (alternative (some ⟨info, mine⟩) (choice game who ⟨info, mine⟩ a)).toReal *
      game.counterfactual (strategy game profile) who 1 info a
  :=
    by
    classical
    have fiber : ∀ history : (execution game).History,
        (information game).infoOf who history.trace = site.1 ↔ At info (sub game history.state) :=
      fun history => here ▸ infoOf_eq_some_iff game history ⟨info, mine⟩
    obtain rfl := mine
    rw [
      GameTheory.Protocol.InformationModel.counterfactualContinuationValue,
      tsum_fintype,
      Finset.sum_congr rfl fun history _ =>
        mul_behavioralContinuationValue recalls profile alternative rfl agree enough history.1
          ((fiber history.1).mp history.2),
      sum_subtype_of_ne_zero (fun history => (information game).infoOf (Info.player info) history.trace = site.1)
        (fun history => ∑ a, (alternative (some ⟨info, rfl⟩) (choice game (Info.player info) ⟨info, rfl⟩ a)).toReal *
          weight game profile (Info.player info) info a history)
        (fun history nonzero => (fiber history).mpr (not_not.mp fun away =>
          nonzero (sum_mul_weight_of_not_at profile (Info.player info) info _ away))),
      Finset.sum_comm
    ]
    exact Finset.sum_congr rfl fun a _ => by
      rw [
        ← Finset.mul_sum,
          sum_weight
      ]

/-- Counterfactual regret agrees: GameTheory's `counterfactualRegret` of a replacement at one infoset, on the
compiled game with decision recall, is the replacement's advantage over the profile on our counterfactual values
of the infoset's edges. -/
theorem
  counterfactualRegret_compile
    {game        : Game I}
    (recalls     : (information game).DecisionRecall)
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
    (information game).counterfactualRegret profile who site
      (fun final => utility game final who) ((information game).truncatedRunner fuel) alternative =
    ∑ a,
    ((alternative (some ⟨info, mine⟩) (choice game who ⟨info, mine⟩ a)).toReal -
     (profile who  (some ⟨info, mine⟩) (choice game who ⟨info, mine⟩ a)).toReal) *
    game.counterfactual (strategy game profile) who 1 info a
  :=
    by
    rw [
      GameTheory.Protocol.InformationModel.counterfactualRegret,
      counterfactualContinuationValue_compile recalls profile site mine here alternative agree enough,
      counterfactualContinuationValue_compile recalls profile site mine here (profile who) (fun _ _ => rfl) enough,
      ← Finset.sum_sub_distrib
    ]
    exact Finset.sum_congr rfl fun a _ => (sub_mul _ _ _).symm

end Bridge
