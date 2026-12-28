import Mccfr.Extensive
import Mccfr.Trunk.Nodes
import Mccfr.Trunk.Recalls

/-- A game tree with perfect recall and a subgame of it, whose infosets, those `inside`, are met nowhere above it: play
enters at one of the states `S`, where every player has `known` its own choices so far. -/
structure
  Subgame
    (I : Type*)
    [Info I E P]
    (S : Type*)
  where
    trunk    : Trunk I S
    rest     : S → Game I
    inside   : Finset I
    past     : InfosetPast I
    known    : S → P → History I
    above    : trunk.Nodes fun info => info ∉ inside
    below    : ∀ state, (rest state).Nodes fun info => info ∈ inside
    entered  : ∀ state player, ∀ choice ∈ known state player, choice.1 ∉ inside
    perfect  : trunk.Recalls past known fun _ => []
    recalled : ∀ state, (rest state).Recalls past (known state)

namespace Subgame

variable
  [Info I E P]
  {S : Type*}
  (subgame : Subgame I S)

/-- The whole game, of which the subgame is a part. -/
def
  whole
  :
    Extensive I
  where
    game    := subgame.trunk.whole subgame.rest
    past    := subgame.past
    perfect := subgame.trunk.recalls_whole subgame.recalled subgame.perfect

end Subgame
