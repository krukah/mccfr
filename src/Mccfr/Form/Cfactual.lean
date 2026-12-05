import Mccfr.Form.Induction
import Mccfr.Form.Value
import Mccfr.Table
namespace Form

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]
  [DecidableEq I]

/-- At `player`'s infosets: each edge's value, weighted by the others' reach. Rust: `Flow::cfactual_value`. -/
noncomputable def
  cfactual
    (strategy : Strategy I)
    (player   : Player)
    (reach    : ℝ)
    (game     : Form I)
  :
    Table I
  :=
    match game with
    | ending _ =>
      0
    | chance odds child =>
      ∑ e, (child e).cfactual strategy player (reach * odds.density e)
    | choice info child =>
      if Info.player info = player
      then
        Pi.single info (fun a => reach * (child a).value strategy player) +
        ∑ a, (child a).cfactual strategy player reach
      else
        ∑ a, (child a).cfactual strategy player (reach * (strategy info).density a)

/-- At a chance node, counterfactual values pass to the children, scaled by the odds. -/
theorem
  cfactual_chance
    (strategy : Strategy I)
    (player   : Player)
    (reach    : ℝ)
    (info     : I)
    (edge     : Menu info)
    (odds     : Simplex E)
    (child    : E → Form I)
  :
    (chance odds child).cfactual strategy player reach info edge =
    ∑ e, (child e).cfactual strategy player (reach * odds.density e) info edge
  :=
    by
    simp [cfactual]

/-- At its own node, an edge's value: the others' reach times what the edge leads to, plus below. -/
theorem
  cfactual_self
    (strategy : Strategy I)
    (reach    : ℝ)
    (node     : I)
    (edge     : Menu node)
    (child    : Menu node → Form I)
  :
    (choice node child).cfactual strategy (Info.player node) reach node edge =
    reach * (child edge).value strategy (Info.player node) +
    ∑ a, (child a).cfactual strategy (Info.player node) reach node edge
  :=
    by
    simp [cfactual]

/-- At a node the player owns, another infoset's values are its children's. -/
theorem
  cfactual_myturn
    (strategy : Strategy I)
    (reach    : ℝ)
    (info     : I)
    (edge     : Menu info)
    {node     : I}
    (child    : Menu node → Form I)
    (moved    : info ≠ node)
  :
    (choice node child).cfactual strategy (Info.player node) reach info edge =
    ∑ a, (child a).cfactual strategy (Info.player node) reach info edge
  :=
    by
    simp [
      cfactual,
      Pi.single_eq_of_ne moved
    ]

/-- At a node the player does not own, values pass to the children, scaled by the strategy. -/
theorem
  cfactual_urturn
    (strategy : Strategy I)
    {player   : Player}
    (reach    : ℝ)
    (info     : I)
    (edge     : Menu info)
    {node     : I}
    (child    : Menu node → Form I)
    (distinct : Info.player node ≠ player)
  :
    (choice node child).cfactual strategy player reach info edge =
    ∑ a, (child a).cfactual strategy player (reach * (strategy node).density a) info edge
  :=
    by
    simp [
      cfactual,
      distinct
    ]

/-- Below `game`, `player`'s counterfactual values stay empty at `info`, another player's infoset. -/
def
  Silent
    (strategy : Strategy I)
    (info     : I)
    (player   : Player)
    (game     : Form I)
  :
    Prop
  :=
    Info.player info ≠ player →
    ∀ reach, game.cfactual strategy player reach info = 0

theorem
  silent_ending
    {strategy : Strategy I}
    {info     : I}
    {player   : Player}
    (payoff   : ℝ)
  :
    (ending payoff).Silent strategy info player
  :=
    fun _ _ => rfl

theorem
  silent_chance
    {strategy : Strategy I}
    {info     : I}
    {player   : Player}
    (odds     : Simplex E)
    (child    : E → Form I)
    (previous : ∀ e, (child e).Silent strategy info player)
  :
    (chance odds child).Silent strategy info player
  :=
    by
    intro apart _
    simp [
      cfactual,
      fun e => previous e apart
    ]

theorem
  silent_myturn
    {strategy : Strategy I}
    {info     : I}
    (node     : I)
    (child    : Menu node → Form I)
    (previous : ∀ a, (child a).Silent strategy info (Info.player node))
  :
    (choice node child).Silent strategy info (Info.player node)
  :=
    by
    intro apart _
    have moved : info ≠ node := fun same => apart (same ▸ rfl)
    simp [
      cfactual,
      Pi.single_eq_of_ne moved,
      fun a => previous a apart
    ]

theorem
  silent_urturn
    {strategy : Strategy I}
    {info     : I}
    {player   : Player}
    (node     : I)
    (child    : Menu node → Form I)
    (distinct : Info.player node ≠ player)
    (previous : ∀ a, (child a).Silent strategy info player)
  :
    (choice node child).Silent strategy info player
  :=
    by
    intro apart _
    simp [
      cfactual,
      distinct,
      fun a => previous a apart
    ]

/-- Counterfactual values for `player` stay empty at the other player's infosets. -/
theorem
  silent
    (strategy : Strategy I)
    (info     : I)
    (player   : Player)
    (game     : Form I)
  :
    game.Silent strategy info player
  :=
    player_induction
      (motive := fun player game => game.Silent strategy info player)
      silent_ending
      silent_chance
      silent_myturn
      silent_urturn
      player
      game

/-- Below `game`, counterfactual values scale with the others' reach. -/
def
  Scales
    (strategy : Strategy I)
    (scale    : ℝ)
    (player   : Player)
    (game     : Form I)
  :
    Prop
  :=
    ∀ reach,
            game.cfactual strategy player (reach * scale) =
    scale • game.cfactual strategy player reach

theorem
  scales_ending
    {strategy : Strategy I}
    {scale    : ℝ}
    {player   : Player}
    (payoff   : ℝ)
  :
    (ending payoff).Scales strategy scale player
  :=
    by
    intro _
    simp [cfactual]

theorem
  scales_chance
    {strategy : Strategy I}
    {scale    : ℝ}
    {player   : Player}
    (odds     : Simplex E)
    (child    : E → Form I)
    (previous : ∀ e, (child e).Scales strategy scale player)
  :
    (chance odds child).Scales strategy scale player
  :=
    by
    simp only [Scales] at previous ⊢
    intro _
    simp only [
        cfactual,
        Finset.smul_sum,
      ← previous,
        mul_right_comm
    ]

theorem
  scales_myturn
    {strategy : Strategy I}
    {scale    : ℝ}
    (node     : I)
    (child    : Menu node → Form I)
    (previous : ∀ a, (child a).Scales strategy scale (Info.player node))
  :
    (choice node child).Scales strategy scale (Info.player node)
  :=
    by
    simp only [Scales] at previous ⊢
    intro _
    simp only [
        cfactual,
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
  scales_urturn
    {strategy : Strategy I}
    {scale    : ℝ}
    {player   : Player}
    (node     : I)
    (child    : Menu node → Form I)
    (distinct : Info.player node ≠ player)
    (previous : ∀ a, (child a).Scales strategy scale player)
  :
    (choice node child).Scales strategy scale player
  :=
    by
    simp only [Scales] at previous ⊢
    intro _
    simp only [
        cfactual,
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
    (player   : Player)
    (game     : Form I)
  :
    game.Scales strategy scale player
  :=
    player_induction
      (motive := fun player game => game.Scales strategy scale player)
      scales_ending
      scales_chance
      scales_myturn
      scales_urturn
      player
      game

/-- Drawing a child by `weights` averages to weighting the children. -/
theorem
  sum_smul_cfactual
    {Index    : Type*}
    [Fintype Index]
    (strategy : Strategy I)
    (player   : Player)
    (weights  : Index → ℝ)
    (child    : Index → Form I)
  :
    ∑ i, weights i • ((child i).cfactual strategy player 1, (child i).value strategy player) =
    (∑ i, (child i).cfactual strategy player (1 * weights i),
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

end Form
