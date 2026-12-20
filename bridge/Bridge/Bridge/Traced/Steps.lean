import Bridge.Bridge.Traced

namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

variable
  {game     : Game I}
  {past     : InfosetPast I}
  {source   : List E}
  {target   : List E}
  {prior    : (execution game).Trace source}
  {joint    : P → Option E}
  {legal    : (execution game).Legal source joint}
  {realized : target ∈ ((execution game).step source ⟨joint, legal⟩).support}

theorem
  traced_roll
    {odds     : Simplex E}
    {child    : E → Game I}
    (here     : sub game source = Game.roll odds child)
    (previous : Traced game past prior)
  :
    Traced game past (prior.extend joint legal realized)
  :=
    by
    obtain ⟨seen, recalled, played⟩ := previous
    obtain ⟨e, rfl⟩ := exists_cons_of_mem_support_step_roll game here ⟨joint, legal⟩ realized
    have allowed : Allows (sub game source) joint := legal.2
    rw [here] at recalled allowed
    refine ⟨seen, ?_, fun player => ?_⟩
    · rw [sub_cons_roll here e]
      exact recalled e
    · refine ((information game).ownPlay_extend player prior joint legal realized).trans ?_
      rw [eq_none_of_isLegalJoint allowed not_false]
      exact played player

theorem
  traced_move
    {info     : I}
    {child    : Menu info → Game I}
    (here     : sub game source = Game.move info child)
    (previous : Traced game past prior)
  :
    Traced game past (prior.extend joint legal realized)
  :=
    by
    obtain ⟨seen, recalled, played⟩ := previous
    obtain ⟨a, rfl, rfl⟩ := exists_lift_of_mem_support_step_move game here ⟨joint, legal⟩ realized
    rw [here] at recalled
    refine ⟨Function.update seen (Info.player info) (⟨info, a⟩ :: past info), ?_, fun player => ?_⟩
    · exact (sub_cons_move here a).symm ▸ recalled.2 a
    · refine ((information game).ownPlay_extend player prior _ _ realized).trans ?_
      by_cases mine : Info.player info = player
      · obtain rfl := mine
        simp [
          lift,
          encode,
          played,
          recalled.1,
          infoOf_move game ⟨source, prior⟩ here
        ]
      · simp [
          lift,
          mine,
          played,
          Function.update_of_ne (Ne.symm mine)
        ]

end Bridge
