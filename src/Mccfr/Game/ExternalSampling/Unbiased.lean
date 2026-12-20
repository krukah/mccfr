import Mccfr.Game.ExternalSampling
import Mccfr.Game.Walk.Unbiased
namespace Game

variable
  [Info I E P]
  [DecidableEq E]

/-- External sampling is unbiased: its expected values are the exact counterfactual values and value. -/
theorem
  externalSampling_unbiased
    (strategy : Strategy I)
    (player   : P)
    (game     : Game I)
  :
    (game.externalSampling strategy player).mean id =
    (game.counterfactual strategy player 1, game.value strategy player)
  :=
    unbiased
      (fun _ _ => by
        simp [Simplex.mean_total, Simplex.mean_of_isLinearMap (Draw.single _ _ _).isLinear])
      player
      game

end Game
