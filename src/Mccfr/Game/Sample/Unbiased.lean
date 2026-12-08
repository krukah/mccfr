import Mccfr.Game.Sample
import Mccfr.Game.Walk.Unbiased
namespace Game

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [DecidableEq I]
  [DecidableEq E]

/-- External sampling is unbiased: its expected values are the exact counterfactual values and value. -/
theorem
  sample_unbiased
    (strategy : Strategy I)
    (player   : P)
    (game     : Game I)
  :
    (game.sample strategy player).mean id =
    (game.counterfactual strategy player 1, game.value strategy player)
  :=
    unbiased
      (fun _ _ => by
        simp only [
          Simplex.mean_total,
          Simplex.mean_map,
          id_eq,
          Simplex.mean_of_isLinearMap (Draw.single _ _ _).isLinear
        ])
      player
      game

end Game
