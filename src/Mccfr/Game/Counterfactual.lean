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

theorem
  silent_leaf
    {strategy : Strategy I}
    {info     : I}
    {player   : P}
    (reward   : P → ℝ)
  :
    (leaf reward).Silent strategy info player
  :=
    fun _ _ => rfl

theorem
  silent_roll
    {strategy : Strategy I}
    {info     : I}
    {player   : P}
    (odds     : Simplex E)
    (child    : E → Game I)
    (previous : ∀ e, (child e).Silent strategy info player)
  :
    (roll odds child).Silent strategy info player
  :=
    by
    intro apart _
    simp [
      counterfactual,
      fun e => previous e apart
    ]

theorem
  silent_mine
    {strategy : Strategy I}
    {info     : I}
    (node     : I)
    (child    : Menu node → Game I)
    (previous : ∀ a, (child a).Silent strategy info (Info.player node))
  :
    (move node child).Silent strategy info (Info.player node)
  :=
    by
    intro apart _
    have moved : info ≠ node := fun same => apart (same ▸ rfl)
    simp [
      counterfactual,
      Pi.single_eq_of_ne moved,
      fun a => previous a apart
    ]

theorem
  silent_them
    {strategy : Strategy I}
    {info     : I}
    {player   : P}
    (node     : I)
    (child    : Menu node → Game I)
    (distinct : Info.player node ≠ player)
    (previous : ∀ a, (child a).Silent strategy info player)
  :
    (move node child).Silent strategy info player
  :=
    by
    intro apart _
    simp [
      counterfactual,
      distinct,
      fun a => previous a apart
    ]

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
      silent_leaf
      silent_roll
      silent_mine
      silent_them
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

theorem
  scales_leaf
    {strategy : Strategy I}
    {scale    : ℝ}
    {player   : P}
    (reward   : P → ℝ)
  :
    (leaf reward).Scales strategy scale player
  :=
    by
    intro _
    simp [counterfactual]

theorem
  scales_roll
    {strategy : Strategy I}
    {scale    : ℝ}
    {player   : P}
    (odds     : Simplex E)
    (child    : E → Game I)
    (previous : ∀ e, (child e).Scales strategy scale player)
  :
    (roll odds child).Scales strategy scale player
  :=
    by
    intro _
    simp only [
        counterfactual,
        Finset.smul_sum,
      ← previous,
        mul_right_comm
    ]

theorem
  scales_mine
    {strategy : Strategy I}
    {scale    : ℝ}
    (node     : I)
    (child    : Menu node → Game I)
    (previous : ∀ a, (child a).Scales strategy scale (Info.player node))
  :
    (move node child).Scales strategy scale (Info.player node)
  :=
    by
    intro _
    simp only [
        counterfactual,
        ↓reduceIte,
        smul_add,
        Finset.smul_sum,
        previous,
      ← Pi.single_smul
    ]
    congr 2
    funext a
    simp only [
      Pi.smul_apply,
      smul_eq_mul
    ]
    ring

theorem
  scales_them
    {strategy : Strategy I}
    {scale    : ℝ}
    {player   : P}
    (node     : I)
    (child    : Menu node → Game I)
    (distinct : Info.player node ≠ player)
    (previous : ∀ a, (child a).Scales strategy scale player)
  :
    (move node child).Scales strategy scale player
  :=
    by
    intro _
    simp only [
        counterfactual,
        distinct,
        ↓reduceIte,
        Finset.smul_sum,
      ← previous,
        mul_right_comm
    ]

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
      scales_leaf
      scales_roll
      scales_mine
      scales_them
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
