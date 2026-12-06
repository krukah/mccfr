import Bridge.Bridge.Run
import GameTheory.Protocol.DecisionRecall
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

/-- Our choice as one entry of `player`'s own-play record in GameTheory: nothing, unless the infoset is its own. -/
def
  encode
    (player : P)
    (chosen : Choice I)
  :
    Option (Option { info : I // Info.player info = player } × E)
  :=
    if mine : Info.player chosen.1 = player
    then some (some ⟨chosen.1, mine⟩, chosen.2.1)
    else none

/-- Along the trace, every player's own-play record in GameTheory is what our recall has `seen`. -/
def
  Traced
    (game  : Game I)
    (past  : Past I)
    {path  : List E}
    (trace : (execution game).Trace path)
  :
    Prop
  :=
    ∃ seen : P → History I,
    (sub game path).Recalls past seen
    ∧
    ∀ player, (information game).ownPlay player trace = (seen player).filterMap (encode player)

variable
  {game     : Game I}
  {past     : Past I}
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

/-- A step keeps every player's own-play record what our recall has seen. -/
theorem
  traced_extend
    (previous : Traced game past prior)
  :
    Traced game past (prior.extend joint legal realized)
  :=
    match here : sub game source with
    | Game.leaf _   => absurd (here ▸ trivial : Stops (sub game source)) legal.1
    | Game.roll _ _ => traced_roll here previous
    | Game.move _ _ => traced_move here previous

/-- Under our perfect recall, every history's own-play records are what the recall has seen. -/
theorem
  traced
    (extensive : Extensive I)
  :
    ∀ (path  : (execution extensive.game).State)
      (trace : (execution extensive.game).Trace path),
    Traced extensive.game extensive.past trace
  :=
    by
    intro path trace
    induction trace with
    | start =>
      exact ⟨fun _ => [], extensive.recalled, fun _ => rfl⟩
    | extend prior joint legal realized previous =>
      exact traced_extend previous

/-- Under our perfect recall, a mover's own-play record in GameTheory is its infoset's past. -/
theorem
  ownPlay_eq_past
    (extensive : Extensive I)
    (history   : (execution extensive.game).History)
    {player    : P}
    {info      : { info : I // Info.player info = player }}
    (seen      : (information extensive.game).infoOf player history.trace = some info)
  :
    (information extensive.game).ownPlay player history.trace = (extensive.past info.1).filterMap (encode player)
  :=
    by
    rw [infoOf_signals] at seen
    obtain ⟨child, here⟩ := exists_move_of_view (sub extensive.game history.state) seen
    obtain ⟨seen, recalled, played⟩ := traced extensive history.state history.trace
    rw [here] at recalled
    rw [
      played,
      ← recalled.1,
      info.2
    ]

/-- Our perfect recall is GameTheory's decision recall on the compiled game. -/
theorem
  decisionRecall_compile
    (extensive : Extensive I)
  :
    (compile extensive.game).information.DecisionRecall
  :=
    by
    intro who site first second
    obtain ⟨info, seen⟩ := exists_view_of_acts (sub extensive.game first.1.state)
      (GameTheory.Protocol.InformationModel.InformationSite.active (information extensive.game) site first)
    have former := (infoOf_signals extensive.game who first.1.trace).trans seen
    have latter := second.2.trans (first.2.symm.trans former)
    exact (ownPlay_eq_past extensive first.1 former).trans (ownPlay_eq_past extensive second.1 latter).symm

end Bridge
