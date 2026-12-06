import Bridge.Bridge.Execution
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

/-- What each player observes: after every step, its view of the node reached. -/
noncomputable abbrev
  signals
    (game : Game I)
  :
    GameTheory.Protocol.InfoSignals (execution game)
  where
    PublicSignal   := List E
    PrivateSignal  := fun _ => Unit
    initialPublic  := []
    initialPrivate := fun _ => Unit.unit
    publicSignal   := fun event => event.target
    privateSignal  := fun _ _ => Unit.unit
    InfoState      := fun player => Option { info : I // Info.player info = player }
    initInfo       := fun player _ path => view (sub game path) player
    pushInfo       := fun player _ _ _ path => view (sub game path) player

/-- A history leaves a player with its view of the node the history reached. -/
theorem
  infoOf_signals
    (game   : Game I)
    (player : P)
    {path   : List E}
    (trace  : GameTheory.Protocol.ExecutionProtocol.Trace (execution game) path)
  :
    (signals game).infoOf player trace = view (sub game path) player
  :=
    match trace with
    | GameTheory.Protocol.ExecutionProtocol.Trace.start          => rfl
    | GameTheory.Protocol.ExecutionProtocol.Trace.extend _ _ _ _ => rfl

/-- A game's information as GameTheory's information model: a mover sees its infoset, everyone else nothing. -/
noncomputable abbrev
  information
    (game : Game I)
  :
    GameTheory.Protocol.InformationModel (execution game)
  where
    toInfoSignals := signals game
    menu          := fun player state => Set.ofPred (Options (E := E) player state)
    menu_adequate := fun player path trace choice => by
      rw [infoOf_signals]
      exact
        match choice with
        | none   => (options_view (sub game path) player).1
        | some a => (options_view (sub game path) player).2 a

/-- Every game of ours is an extensive-form game of GameTheory's. -/
noncomputable abbrev
  compile
    (game : Game I)
  :
    GameTheory.Languages.EFG.Game P
  where
    execution   := execution game
    information := information game
    treeShaped  := isTreeShaped_execution game
    singleMover := fun path _ _ former latter => eq_of_acts (sub game path) former latter

end Bridge
