import Mccfr.Horizon
import Mccfr.Trunk.Limited.Recalls
namespace Horizon

variable
  [Info I E P]
  {S : Type*}
  {H : Type*}
  {D : ℕ}
  [DecidableEq H]
  [NeZero D]

/-- The depth-limited game: at the horizon every player picks one of `continuations` for the rest. -/
noncomputable def
  limited
    (horizon       : Horizon I S H)
    (continuations : Fin D → Strategy I)
  :
    Extensive (Depth I H D)
  where
    game    := horizon.trunk.limited continuations horizon.rest horizon.label
    past    := Depth.past horizon.past horizon.known
    perfect := horizon.trunk.recalls_limited continuations horizon.rest horizon.label horizon.perfect

end Horizon
