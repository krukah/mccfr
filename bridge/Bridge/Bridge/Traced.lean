import Bridge.Bridge.Step.Move
import Bridge.Bridge.Step.Roll
import Bridge.Bridge.Run
import GameTheory.Protocol.DecisionRecall
namespace Bridge

variable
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
    (past  : InfosetPast I)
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
  {past     : InfosetPast I}
  {source   : List E}
  {target   : List E}
  {prior    : (execution game).Trace source}
  {joint    : P → Option E}
  {legal    : (execution game).Legal source joint}
  {realized : target ∈ ((execution game).step source ⟨joint, legal⟩).support}

end Bridge
