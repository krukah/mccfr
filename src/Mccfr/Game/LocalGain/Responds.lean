import Mccfr.Game.LocalGain
import Mccfr.Game.Recall
import Mccfr.Strategy.Reach
import Mccfr.Strategy.Respond
namespace Game

variable
  [Info I E P]
  [DecidableEq E]

/-- Below a node, what `player` gains by answering once at `front` is its local gains there, each scaled by how
often it plays to it. -/
def
  Responds
    (edge     : ∀ info : I, Menu info)
    (onward   : I → Strategy I)
    (strategy : Strategy I)
    (past     : InfosetPast I)
    (front    : Finset I)
    (player   : P)
    (game     : Game I)
  :
    Prop
  :=
    ∀ seen reach,
    game.Recalls past seen →
    (∀ info ∈ front, ¬ (⟨info, edge info⟩ :: past info) <:+ seen player) →
    reach * strategy.reach (seen player) *
    (game.value ((strategy.respond edge onward past front).splice strategy player) player -
     game.value                                                          strategy player) =
    ∑ info ∈ front,
    strategy.reach (past info) * game.localGain (onward info) strategy player reach info (edge info)

end Game
