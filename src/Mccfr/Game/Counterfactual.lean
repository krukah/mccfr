import Mccfr.Game.Induction
import Mccfr.Game.Value
import Mccfr.Table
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

/-- At `player`'s infosets: each edge's value, weighted by the others' reach. -/
noncomputable def
  counterfactual
    (strategy : Strategy I)
    (player   : P)
    (reach    : ℝ)
    (game     : Game I)
  :
    Table I
  :=
    match game with
    | leaf _ =>
      0
    | roll odds child =>
      ∑ e, (child e).counterfactual strategy player (reach * odds.density e)
    | move info child =>
      if Info.player info = player
      then
        Pi.single info (fun a => reach * (child a).value strategy player) +
        ∑ a, (child a).counterfactual strategy player reach
      else
        ∑ a, (child a).counterfactual strategy player (reach * (strategy info).density a)

/-- At a chance node, counterfactual values pass to the children, scaled by the odds. -/
theorem
  counterfactual_roll
    (strategy : Strategy I)
    (player   : P)
    (reach    : ℝ)
    (info     : I)
    (edge     : Menu info)
    (odds     : Simplex E)
    (child    : E → Game I)
  :
    (roll odds child).counterfactual strategy player reach info edge =
    ∑ e, (child e).counterfactual strategy player (reach * odds.density e) info edge
  :=
    by
    simp [counterfactual]

/-- At its own node, an edge's value: the others' reach times what the edge leads to, plus below. -/
theorem
  counterfactual_self
    (strategy : Strategy I)
    (reach    : ℝ)
    (node     : I)
    (edge     : Menu node)
    (child    : Menu node → Game I)
  :
    (move node child).counterfactual strategy (Info.player node) reach node edge =
    reach * (child edge).value strategy (Info.player node) +
    ∑ a, (child a).counterfactual strategy (Info.player node) reach node edge
  :=
    by
    simp [counterfactual]

/-- At a node the player owns, another infoset's values are its children's. -/
theorem
  counterfactual_mine
    (strategy : Strategy I)
    (reach    : ℝ)
    (info     : I)
    (edge     : Menu info)
    {node     : I}
    (child    : Menu node → Game I)
    (moved    : info ≠ node)
  :
    (move node child).counterfactual strategy (Info.player node) reach info edge =
    ∑ a, (child a).counterfactual strategy (Info.player node) reach info edge
  :=
    by
    simp [
      counterfactual,
      Pi.single_eq_of_ne moved
    ]

/-- At a node the player does not own, values pass to the children, scaled by the strategy. -/
theorem
  counterfactual_them
    (strategy : Strategy I)
    {player   : P}
    (reach    : ℝ)
    (info     : I)
    (edge     : Menu info)
    {node     : I}
    (child    : Menu node → Game I)
    (distinct : Info.player node ≠ player)
  :
    (move node child).counterfactual strategy player reach info edge =
    ∑ a, (child a).counterfactual strategy player (reach * (strategy node).density a) info edge
  :=
    by
    simp [
      counterfactual,
      distinct
    ]

/-- Below `game`, `player`'s counterfactual values stay empty at `info`, another player's infoset. -/
def
  Silent
    (strategy : Strategy I)
    (info     : I)
    (player   : P)
    (game     : Game I)
  :
    Prop
  :=
    Info.player info ≠ player →
    ∀ reach, game.counterfactual strategy player reach info = 0

/-- Counterfactual values for `player` stay empty at the other player's infosets. -/
theorem
  silent
    (strategy : Strategy I)
    (info     : I)
    (player   : P)
    (game     : Game I)
  :
    game.Silent strategy info player
  :=
    player_induction
      (motive := fun player game => game.Silent strategy info player)
      (fun _ _ _ => rfl)
      (fun _ _ previous apart _ => by simp [counterfactual, fun e => previous e apart])
      (fun _ _ previous apart _ => by
        simp [counterfactual, Pi.single_eq_of_ne (ne_of_apply_ne _ apart), fun a => previous a apart])
      (fun _ _ distinct previous apart _ => by simp [counterfactual, distinct, fun a => previous a apart])
      player
      game

/-- Below `game`, counterfactual values scale with the others' reach. -/
abbrev
  Scales
    (strategy : Strategy I)
    (scale    : ℝ)
    (player   : P)
    (game     : Game I)
  :
    Prop
  :=
    ∀ reach,
            game.counterfactual strategy player (reach * scale) =
    scale • game.counterfactual strategy player reach

/-- Counterfactual values scale with the others' reach. -/
theorem
  scales
    (strategy : Strategy I)
    (scale    : ℝ)
    (player   : P)
    (game     : Game I)
  :
    game.Scales strategy scale player
  :=
    player_induction
      (motive := fun player game => game.Scales strategy scale player)
      (fun _ _ => by simp [counterfactual])
      (fun _ _ previous _ => by simp only [counterfactual, Finset.smul_sum, ← previous, mul_right_comm])
      (fun _ _ previous _ => by
        simp only [counterfactual, ↓reduceIte, smul_add, Finset.smul_sum, previous, ← Pi.single_smul]
        simp only [Pi.smul_def, smul_eq_mul, mul_assoc, mul_left_comm scale])
      (fun _ _ distinct previous _ => by
        simp only [counterfactual, distinct, ↓reduceIte, Finset.smul_sum, ← previous, mul_right_comm])
      player
      game

/-- A node the others never reach has no counterfactual values. -/
theorem
  counterfactual_zero
    (strategy : Strategy I)
    (player   : P)
    (game     : Game I)
  :
    game.counterfactual strategy player 0 = 0
  :=
    by
    simpa using game.scales strategy 0 player 0

/-- Drawing a child by `weights` averages to weighting the children. -/
theorem
  sum_smul_counterfactual
    {Index    : Type*}
    [Fintype Index]
    (strategy : Strategy I)
    (player   : P)
    (weights  : Index → ℝ)
    (child    : Index → Game I)
  :
    ∑ i, weights i • ((child i).counterfactual strategy player 1, (child i).value strategy player) =
    (∑ i, (child i).counterfactual strategy player (1 * weights i),
     ∑ i, weights i * (child i).value strategy player)
  :=
    by
    refine Prod.ext ?_ ?_
    · simp only [
        Prod.fst_sum,
        Prod.smul_fst
      ]
      exact Finset.sum_congr rfl fun i _ => ((child i).scales strategy (weights i) player 1).symm
    · simp only [
        Prod.snd_sum,
        Prod.smul_snd,
        smul_eq_mul
      ]

end Game
