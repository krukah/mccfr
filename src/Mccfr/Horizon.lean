import Mccfr.Cut.Limited.Recalls
import Mccfr.Extensive

/-- A game tree with perfect recall, cut at a horizon: each label there recalls its player's choices too. -/
structure
  Horizon
    (I : Type*)
    [Info I E P]
    (H : Type*)
  where
    cut     : Cut I H
    past    : InfosetPast I
    known   : P → H → History I
    perfect : cut.PerfectRecall past known

namespace Horizon

variable
  [Info I E P]
  {H : Type*}
  {D : ℕ}
  (horizon : Horizon I H)

/-- The whole game, never cut. -/
def
  whole
  :
    Extensive I
  where
    game    := horizon.cut.whole
    past    := horizon.past
    perfect := horizon.cut.recalls_whole horizon.perfect

/-- The depth-limited game: at the horizon every player picks one of `continuations` for the rest. -/
noncomputable def
  limited
    [DecidableEq H]
    [NeZero D]
    (continuations : Fin D → Strategy I)
  :
    Extensive (Depth I H D)
  where
    game    := horizon.cut.limited continuations
    past    := Depth.past horizon.past horizon.known
    perfect := horizon.cut.recalls_limited continuations horizon.perfect

end Horizon
