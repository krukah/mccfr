import Mccfr.Game.Outcome
import Mccfr.Game.Sample.Unbiased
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

/-- On average, outcome sampling recovers the exact counterfactual values and value. -/
def
  Reweighted
    (explore  : Strategy I)
    (strategy : Strategy I)
    (player   : P)
    (game     : Game I)
  :
    Prop
  :=
    (game.outcome explore strategy player).mean id =
    (game.counterfactual strategy player 1, game.value strategy player)

theorem
  reweighted_roll
    {explore  : Strategy I}
    {strategy : Strategy I}
    {player   : P}
    (odds     : Simplex E)
    (child    : E → Game I)
    (previous : ∀ e, Reweighted explore strategy player (child e))
  :
    Reweighted explore strategy player (roll odds child)
  :=
    by
    simp only [Reweighted] at previous ⊢
    simp only [
      outcome,
      Simplex.mean_bind_eq_sum,
      previous,
      sum_smul_counterfactual,
      counterfactual,
      value
    ]

theorem
  reweighted_them
    {explore  : Strategy I}
    {strategy : Strategy I}
    {player   : P}
    (info     : I)
    (child    : Menu info → Game I)
    (distinct : Info.player info ≠ player)
    (previous : ∀ a, Reweighted explore strategy player (child a))
  :
    Reweighted explore strategy player (move info child)
  :=
    by
    simp only [Reweighted] at previous ⊢
    simp only [
      outcome,
      distinct,
      ↓reduceIte,
      Simplex.mean_bind_eq_sum,
      previous,
      sum_smul_counterfactual,
      counterfactual,
      value
    ]

/-- At the player's own node the edge's probability cancels its inverse weight, so every edge counts once. -/
theorem
  reweighted_mine
    {explore  : Strategy I}
    {strategy : Strategy I}
    (full     : ∀ info a, (explore info).density a ≠ 0)
    (info     : I)
    (child    : Menu info → Game I)
    (previous : ∀ a, Reweighted explore strategy (Info.player info) (child a))
  :
    Reweighted explore strategy (Info.player info) (move info child)
  :=
    by
    simp only [Reweighted] at previous ⊢
    simp only [
      outcome,
      ↓reduceIte,
      Simplex.mean_bind_eq_sum,
      Simplex.mean_map,
      id_eq,
      Simplex.mean_const_smul,
      Simplex.mean_of_isLinearMap (Draw.single _ _ _).isLinear,
      previous,
      smul_smul,
      mul_inv_cancel₀ (full _ _),
      one_smul
    ]
    exact sum_single_counterfactual strategy info child

/-- Outcome sampling under an exploration that can take every edge is unbiased: its expected values are the
exact counterfactual values and value. [Lanctot et al. 2009], Lemma 1. -/
theorem
  reweighted
    {explore  : Strategy I}
    (full     : ∀ info a, (explore info).density a ≠ 0)
    (strategy : Strategy I)
    (player   : P)
    (game     : Game I)
  :
    Reweighted explore strategy player game
  :=
    player_induction
      (fun _ => Simplex.mean_pure _ id)
      reweighted_roll
      (reweighted_mine full)
      reweighted_them
      player
      game

end Game
