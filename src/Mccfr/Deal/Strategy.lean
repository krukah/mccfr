import Mccfr.Deal.Info
import Mccfr.Simplex.Map
import Mccfr.Strategy.Splice
namespace Deal

variable
  [Info I E P]
  {S : Type*}
  [Fintype S]

/-- What a strategy plays after the deal, as a strategy of the game without it. -/
noncomputable def
  played
    (strategy : Strategy (Deal I S))
  :
    Strategy I
  :=
    fun info => (strategy (play info)).map edges.symm

/-- A strategy, after the deal. -/
noncomputable def
  replay
    (strategy : Strategy I)
  :
    Strategy (Deal I S)
  :=
    fun info => (strategy info).map (edges (I := I) (S := S))

@[simp]
theorem
  played_replay
    (strategy : Strategy I)
  :
    played (replay strategy : Strategy (Deal I S)) = strategy
  :=
    funext fun info => Simplex.map_symm_map edges (strategy info)

/-- Deviating after the deal is deviating without it. -/
theorem
  played_splice
    (comparator : Strategy (Deal I S))
    (strategy   : Strategy (Deal I S))
    (player     : P)
  :
    played (comparator.splice strategy player) = (played comparator).splice (played strategy) player
  :=
    funext fun info => apply_ite (Simplex.map edges.symm) (Info.player info = player) _ _

end Deal
