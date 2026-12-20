import Bridge.Bridge.SumsAtNode

namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

variable
  {game    : Game I}
  {profile : GameTheory.Profile (information game).behavioralSignature}
  {info    : I}
  {a       : Menu info}

theorem
  sumsAtNode_them
    {who      : P}
    (node     : I)
    (child    : Menu node → Game I)
    (distinct : Info.player node ≠ who)
    (previous : ∀ chosen, SumsAtNode game profile info a who (child chosen))
  :
    SumsAtNode game profile info a who (Game.move node child)
  :=
    by
    intro mine history here
    have away : ¬ At info (sub game history.state) := by
      rw [here]
      exact fun same => distinct (same ▸ mine)
    rw [
      below_move here,
      weight_of_not_at away,
      zero_add,
      Game.counterfactual,
      Game.gather_them distinct,
      Finset.sum_apply,
      Finset.mul_sum
    ]
    exact Finset.sum_congr rfl fun chosen _ => by
      rw [
        previous chosen mine (moved game history here chosen) (sub_cons_move here chosen),
        counterfactualReach_moved_them game profile history here distinct,
      ← Game.counterfactual,
        (child chosen).scales (strategy game profile) ((strategy game profile node).density chosen) who 1,
        mul_assoc
      ]
      exact rfl

end Bridge
