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
  sumsAtNode_self
    (child    : Menu info → Game I)
    (previous : ∀ chosen, SumsAtNode game profile info a (Info.player info) (child chosen))
  :
    SumsAtNode game profile info a (Info.player info) (Game.move info child)
  :=
    by
    intro _ history here
    rw [
      below_move here,
      weight_of_at here,
      Game.counterfactual,
      Game.gather_self,
      Pi.add_apply,
      Finset.sum_apply,
      one_mul,
      mul_add,
      Finset.mul_sum
    ]
    exact congrArg _ (Finset.sum_congr rfl fun chosen _ => by
      rw [
        previous chosen rfl (moved game history here chosen) (sub_cons_move here chosen),
        counterfactualReach_moved_mine
      ])

end Bridge
