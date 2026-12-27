import Mccfr.Depth.Info
import Mccfr.Simplex.Bind
import Mccfr.Strategy.Splice
namespace Depth

variable
  [Info I E P]
  {H : Type*}
  {D : ℕ}
  [DecidableEq H]
  [NeZero D]

/-- What a depth-limited strategy plays above the horizon, as a strategy of the whole game. -/
noncomputable def
  played
    (strategy : Strategy (Depth I H D))
  :
    Strategy I
  :=
    fun info => (strategy (play info)).map edges.symm

/-- Which continuation a depth-limited strategy picks at the horizon, by player and label. -/
noncomputable def
  picked
    (strategy : Strategy (Depth I H D))
    (seat     : P × H)
  :
    Simplex (Fin D)
  :=
    (strategy (pick seat.1 seat.2)).map picks.symm

/-- Above the horizon, a deviation plays the comparator at its player's infosets and the strategy at the rest. -/
theorem
  played_splice
    (comparator : Strategy (Depth I H D))
    (strategy   : Strategy (Depth I H D))
    (player     : P)
  :
    played (comparator.splice strategy player) = (played comparator).splice (played strategy) player
  :=
    funext fun info => apply_ite (Simplex.map edges.symm) (Info.player info = player) _ _

/-- At the horizon, everyone but the deviating player picks as the strategy does. -/
theorem
  picked_splice_of_ne
    (comparator : Strategy (Depth I H D))
    (strategy   : Strategy (Depth I H D))
    {player     : P}
    {seat       : P × H}
    (apart      : seat.1 ≠ player)
  :
    picked (comparator.splice strategy player) seat = picked strategy seat
  :=
    congrArg (Simplex.map picks.symm) (ite_eq_right apart)

/-- `strategy` above the horizon, and the continuation `index` at it. -/
noncomputable def
  follow
    (strategy : Strategy I)
    (index    : Fin D)
  :
    Strategy (Depth I H D)
  :=
    Sum.rec (fun info => (strategy info).map edges) fun _ => Simplex.pure (picks index)

/-- What `follow` plays above the horizon is its strategy. -/
@[simp]
theorem
  played_follow
    (strategy : Strategy I)
    (index    : Fin D)
  :
    played (follow (H := H) strategy index) = strategy
  :=
    funext fun info => Simplex.map_symm_map edges (strategy info)

/-- What `follow` picks at the horizon is its continuation. -/
@[simp]
theorem
  picked_follow
    (strategy : Strategy I)
    (index    : Fin D)
    (seat     : P × H)
  :
    picked (follow (H := H) strategy index) seat = Simplex.pure index
  :=
    (Simplex.map_pure picks.symm (picks index)).trans (congrArg Simplex.pure (picks.symm_apply_apply index))

end Depth
