import Bridge.Bridge.Regret
import Bridge.Bridge.Regret.Update

namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

/-- At a history that decides at the infoset, counterfactual reach times GameTheory's continuation value is the
replacement's average of the edges' contributions. -/
theorem
  mul_behavioralContinuationValue
    {game        : Game I}
    (recalls     : (information game).DecisionRecall)
    (profile     : GameTheory.Profile (information game).behavioralSignature)
    {who         : P}
    (alternative : (information game).BehavioralPolicy who)
    {info        : I}
    (mine        : Info.player info = who)
    (agree       : ∀ state, state ≠ some ⟨info, mine⟩ → alternative state = profile who state)
    {fuel        : ℕ}
    (enough      : depth game ≤ fuel)
    (history     : (execution game).History)
    (found       : At info (sub game history.state))
  :
    counterfactualReach game profile who history *
    (information game).behavioralContinuationValue profile who alternative
      (fun final => utility game final who) ((information game).truncatedRunner fuel) history =
    ∑ a, (alternative (some ⟨info, mine⟩) (choice game who ⟨info, mine⟩ a)).toReal *
      weight game profile who info a history
  :=
    by
    obtain ⟨child, there⟩ := exists_move_of_at (sub game history.state) found
    rw [
      behavioralContinuationValue_truncatedRunner game profile who alternative enough,
      there
    ]
    simp only [
      Game.value,
      Finset.mul_sum
    ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [
      weight_of_at there,
      value_update_child recalls profile alternative mine agree history there a,
      density_strategy_update game profile alternative mine a
    ]
    ring

/-- Away from the infoset, no edge's contribution is anything. -/
theorem
  sum_mul_weight_of_not_at
    {game    : Game I}
    (profile : GameTheory.Profile (information game).behavioralSignature)
    (who     : P)
    (info    : I)
    (scale   : Menu info → ℝ)
    {history : (execution game).History}
    (away    : ¬ At info (sub game history.state))
  :
    ∑ a, scale a * weight game profile who info a history = 0
  :=
    Finset.sum_eq_zero fun a _ => by
      rw [
        weight_of_not_at away,
        mul_zero
      ]

end Bridge
