import Bridge.Bridge.Reach

namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

variable
  (game    : Game I)
  (profile : GameTheory.Profile (information game).behavioralSignature)
  (history : (execution game).History)

/-- The focal player's own move leaves its counterfactual reach unchanged. -/
theorem
  counterfactualReach_moved_mine
    {info  : I}
    {child : Menu info → Game I}
    (here  : sub game history.state = Game.move info child)
    (a     : Menu info)
  :
    counterfactualReach game profile (Info.player info) (moved game history here a) =
    counterfactualReach game profile (Info.player info) history
  :=
    by
    rw [
      moved,
      counterfactualReach_extend,
      Finset.prod_eq_one fun other member =>
        (information game).choiceProb_eq_one_of_not_active profile history.trace _
          (not_acts_of_move here (Finset.ne_of_mem_erase member)),
      step_move game here _ (a := a.1) (by simp only [here, lift, ↓reduceIte]),
      PMF.pure_apply
    ]
    simp

/-- Another player's move multiplies counterfactual reach by its policy's weight on the edge. -/
theorem
  counterfactualReach_moved_them
    {who      : P}
    {info     : I}
    {child    : Menu info → Game I}
    (here     : sub game history.state = Game.move info child)
    (distinct : Info.player info ≠ who)
    (a        : Menu info)
  :
    counterfactualReach game profile who (moved game history here a) =
    counterfactualReach game profile who history *
    (strategy game profile info).density a
  :=
    by
    rw [
      moved,
      counterfactualReach_extend,
      Finset.prod_eq_single (Info.player info)
        (fun other _ apart =>
          (information game).choiceProb_eq_one_of_not_active profile history.trace _ (not_acts_of_move here apart))
        (fun absent => absurd (Finset.mem_erase.mpr ⟨distinct, Finset.mem_univ _⟩) absent),
      step_move game here _ (a := a.1) (by simp only [here, lift, ↓reduceIte]),
      PMF.pure_apply,
      toReal_policy game (profile (Info.player info)) (infoOf_move game history here) _ a
        (by simp only [GameTheory.Protocol.InformationModel.choicesOfLegal, here, lift, ↓reduceIte]),
      strategy,
      Simplex.density_mk
    ]
    simp

end Bridge
