import Mccfr.Game.Walk
import Mccfr.Draw.Single
import Mccfr.Simplex.Total
import Mccfr.Game.Counterfactual
namespace Game

variable
  [Info I E P]

/-- On average, the walk recovers the exact counterfactual values and value. -/
def
  Unbiased
    (branch   : ∀ info : I, (Menu info → Simplex (Draw I)) → Simplex (Draw I))
    (strategy : Strategy I)
    (player   : P)
    (game     : Game I)
  :
    Prop
  :=
    (game.walk branch strategy player).mean id =
    (game.counterfactual strategy player 1, game.value strategy player)

variable
  {branch   : ∀ info : I, (Menu info → Simplex (Draw I)) → Simplex (Draw I)}
  {strategy : Strategy I}
  [DecidableEq E]

/-- A walk whose branch records each child's mean is unbiased: its expected values are the exact counterfactual
values and value. -/
theorem
  unbiased
    (lifts  : ∀ info draws, (branch info draws).mean id = ∑ a, Draw.single strategy info a ((draws a).mean id))
    (player : P)
    (game   : Game I)
  :
    Unbiased branch strategy player game
  :=
    player_induction
      (leaf := fun _ => Simplex.mean_pure _ id)
      (roll := fun _ _ previous => by
        simp only [Unbiased] at previous ⊢
        simp only [
          walk,
          Simplex.mean_bind_eq_sum,
          previous,
          sum_smul_counterfactual,
          gather,
          value
        ])
      (mine := fun _ _ previous => by
        simp only [Unbiased] at previous ⊢
        simp only [
          walk,
          ↓reduceIte,
          lifts,
          previous,
          Draw.sum_single,
          gather,
          one_mul,
          value,
          add_comm
        ]
        rfl)
      (them := fun _ _ distinct previous => by
        simp only [Unbiased] at previous ⊢
        simp only [
          walk,
          distinct,
          ↓reduceIte,
          Simplex.mean_bind_eq_sum,
          previous,
          sum_smul_counterfactual,
          gather,
          value
        ])
      player
      game

end Game
