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
  sumsAtNode_roll
    {who      : P}
    (odds     : Simplex E)
    (child    : E → Game I)
    (previous : ∀ e, SumsAtNode game profile info a who (child e))
  :
    SumsAtNode game profile info a who (Game.roll odds child)
  :=
    by
    intro mine history here
    have away : ¬ At info (sub game history.state) := by
      rw [here]
      exact not_false
    have each :
        ∀ e : { e : E // odds.density e ≠ 0 },
          below game profile who info a (rolled game history here e) =
          counterfactualReach game profile who history *
          (child e.1).counterfactual (strategy game profile) who (1 * odds.density e.1) info a := by
      intro e
      rw [
        previous e.1 mine (rolled game history here e) (sub_cons_roll here e.1),
        counterfactualReach_rolled,
        (child e.1).scales (strategy game profile) (odds.density e.1) who 1,
        mul_assoc
      ]
      exact rfl
    rw [
      below_roll here,
      weight_of_not_at away,
      zero_add,
      Game.counterfactual,
      Game.gather_roll,
      Finset.sum_apply,
      Finset.mul_sum,
      Finset.sum_congr rfl fun e _ => each e
    ]
    exact sum_subtype_of_ne_zero (fun e => odds.density e ≠ 0) _ fun e =>
      mul_ne_zero_right_of_cut game profile info a who history odds child e

end Bridge
