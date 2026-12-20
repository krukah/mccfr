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
  sumsAtNode_mine
    (node     : I)
    (child    : Menu node → Game I)
    (apart    : info ≠ node)
    (previous : ∀ chosen, SumsAtNode game profile info a (Info.player node) (child chosen))
  :
    SumsAtNode game profile info a (Info.player node) (Game.move node child)
  :=
    by
    intro mine history here
    have away : ¬ At info (sub game history.state) := by
      rw [here]
      exact fun same => apart same.symm
    rw [
      below_move here,
      weight_of_not_at away,
      zero_add,
      Game.counterfactual,
      Game.gather_mine apart,
      Finset.sum_apply,
      Finset.mul_sum
    ]
    exact Finset.sum_congr rfl fun chosen _ => by
      rw [
        previous chosen mine (moved game history here chosen) (sub_cons_move here chosen),
        counterfactualReach_moved_mine
      ]

end Bridge
