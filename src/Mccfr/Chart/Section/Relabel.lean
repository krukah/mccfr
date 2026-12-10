import Mccfr.Chart.Section
import Mccfr.Game
namespace Chart.Section

variable
  {I : Type*}
  {J : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [Info J E P]
  {chart : Chart I J}

/-- The fine tree with each infoset relabelled by its image, each coarse edge followed by its lift; leaves and chance
are kept as they are. -/
def
  relabel
    (lifting : chart.Section)
    (game    : Game I)
  :
    Game J
  :=
    match game with
    | .leaf reward     => .leaf reward
    | .roll odds child => .roll odds fun e => lifting.relabel (child e)
    | .move info child => .move (chart.map info) fun a => lifting.relabel (child (lifting.lift info a))

end Chart.Section
