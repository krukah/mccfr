import Bridge.Bridge.Traced
import Bridge.Bridge.Traced.Steps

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
