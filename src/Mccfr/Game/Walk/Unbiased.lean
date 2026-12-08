import Mccfr.Game.Induction
import Mccfr.Game.Walk
import Mccfr.Draw.Single
import Mccfr.Simplex.Total
import Mccfr.Game.Counterfactual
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
  {player   : P}

theorem
  unbiased_roll
    (odds     : Simplex E)
    (child    : E → Game I)
    (previous : ∀ e, Unbiased branch strategy player (child e))
  :
    Unbiased branch strategy player (roll odds child)
  :=
    by
    simp only [Unbiased] at previous ⊢
    simp only [
      walk,
      Simplex.mean_bind_eq_sum,
      previous,
      sum_smul_counterfactual,
      counterfactual,
      value
    ]

theorem
  unbiased_them
    (info     : I)
    (child    : Menu info → Game I)
    (distinct : Info.player info ≠ player)
    (previous : ∀ a, Unbiased branch strategy player (child a))
  :
    Unbiased branch strategy player (move info child)
  :=
    by
    simp only [Unbiased] at previous ⊢
    simp only [
      walk,
      distinct,
      ↓reduceIte,
      Simplex.mean_bind_eq_sum,
      previous,
      sum_smul_counterfactual,
      counterfactual,
      value
    ]

variable
  [DecidableEq E]

/-- At the player's own node, a branch that records each child's mean recovers the node's exact values. -/
theorem
  unbiased_mine
    (lifts    : ∀ info draws, (branch info draws).mean id = ∑ a, Draw.single strategy info a ((draws a).mean id))
    (info     : I)
    (child    : Menu info → Game I)
    (previous : ∀ a, Unbiased branch strategy (Info.player info) (child a))
  :
    Unbiased branch strategy (Info.player info) (move info child)
  :=
    by
    simp only [Unbiased] at previous ⊢
    simp only [
      walk,
      ↓reduceIte,
      lifts,
      previous,
      Draw.sum_single
    ]
    refine Prod.ext ?_ ?_
    · simp only [
        counterfactual,
        ↓reduceIte,
        one_mul
      ]
      exact add_comm _ _
    · simp only [
        value,
        dotProduct
      ]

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
      (fun _ => Simplex.mean_pure _ id)
      unbiased_roll
      (unbiased_mine lifts)
      unbiased_them
      player
      game

end Game
