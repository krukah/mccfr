import Mccfr.Extensive
import Mccfr.Trunk.Recalls

/-- A game tree with perfect recall, cut at a horizon: play stops at one of the states `S`, where every player knows a
`label` that recalls its own choices so far, with the `rest` of the game still to play. -/
structure
  Horizon
    (I : Type*)
    [Info I E P]
    (S : Type*)
    (H : Type*)
  where
    trunk    : Trunk I S
    rest     : S → Game I
    label    : S → P → H
    past     : InfosetPast I
    known    : P → H → History I
    perfect  : trunk.Recalls past (fun state player => known player (label state player)) fun _ => []
    recalled : ∀ state, (rest state).Recalls past fun player => known player (label state player)

namespace Horizon

variable
  [Info I E P]
  {S : Type*}
  {H : Type*}

/-- The whole game, never cut. -/
def
  whole
    (horizon : Horizon I S H)
  :
    Extensive I
  where
    game    := horizon.trunk.whole horizon.rest
    past    := horizon.past
    perfect := horizon.trunk.recalls_whole horizon.recalled horizon.perfect

end Horizon
