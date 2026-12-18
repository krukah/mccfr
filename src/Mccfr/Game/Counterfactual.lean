import Mccfr.Game.Gather
import Mccfr.Game.Value
import Mccfr.Table
namespace Game

variable
  [Info I E P]

/-- At `player`'s infosets: each edge's value, weighted by the others' reach. -/
noncomputable abbrev
  counterfactual
    (strategy : Strategy I)
    (player   : P)
    (reach    : ℝ)
    (game     : Game I)
  :
    Table I
  :=
    game.gather (fun _ child reach a => reach * (child a).value strategy player) strategy player reach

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
      (leaf := fun _ _ _ => rfl)
      (roll := fun _ _ previous apart _ => by simp [gather, fun e => previous e apart])
      (mine := fun _ _ previous apart _ => by
        simp [gather, Pi.single_eq_of_ne (ne_of_apply_ne _ apart), fun a => previous a apart])
      (them := fun _ _ distinct previous apart _ => by simp [gather, distinct, fun a => previous a apart])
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
      (leaf := fun _ _ => by simp [gather])
      (roll := fun _ _ previous _ => by simp only [gather, Finset.smul_sum, ← previous, mul_right_comm])
      (mine := fun _ _ previous _ => by
        simp only [
          gather,
          ↓reduceIte,
          smul_add,
          Finset.smul_sum,
          previous,
          ← Pi.single_smul
        ]
        simp only [Pi.smul_def, smul_eq_mul, mul_assoc, mul_left_comm scale])
      (them := fun _ _ distinct previous _ => by
        simp only [
          gather,
          distinct,
          ↓reduceIte,
          Finset.smul_sum,
          ← previous,
          mul_right_comm
        ])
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
    simp only [
      Prod.ext_iff,
      Prod.fst_sum,
      Prod.smul_fst,
      Prod.snd_sum,
      Prod.smul_snd,
      smul_eq_mul,
      scales,
      and_true
    ]

end Game
