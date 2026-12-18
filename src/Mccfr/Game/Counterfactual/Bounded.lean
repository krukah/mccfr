import Mccfr.Game.Leaves
import Mccfr.Simplex.DotProduct
import Mccfr.Game.Counterfactual
import Mccfr.Game.Counterfactual.Mass
import Mccfr.Strategy.Uniform
namespace Game

variable
  [Info I E P]

/-- Every leaf pays every player within `bound` of zero. -/
def
  Bounded
    (bound : ℝ)
    (game  : Game I)
  :
    Prop
  :=
    game.Leaves fun reward => ∀ player, |reward player| ≤ bound

/-- A game bounded by `bound` is bounded by anything larger. -/
theorem
  bounded_of_le
    {bound   : ℝ}
    {larger  : ℝ}
    (widened : bound ≤ larger)
    (game    : Game I)
    (bounded : game.Bounded bound)
  :
    game.Bounded larger
  :=
    Game.rec
      (fun _ bounded player => (bounded player).trans widened)
      (fun _ _ previous bounded e => previous e (bounded e))
      (fun _ _ previous bounded a => previous a (bounded a))
      game
      bounded

/-- A bounded game's value is bounded, whatever the strategy. -/
theorem
  abs_value_le
    (strategy : Strategy I)
    (player   : P)
    {bound    : ℝ}
    (game     : Game I)
    (bounded  : game.Bounded bound)
  :
    |game.value strategy player| ≤ bound
  :=
    Game.rec
      (fun _ bounded => bounded player)
      (fun odds _ previous bounded =>
        odds.abs_dotProduct_le_of_forall_abs_le fun e => previous e (bounded e))
      (fun info _ previous bounded =>
        (strategy info).abs_dotProduct_le_of_forall_abs_le fun a => previous a (bounded a))
      game
      bounded

/-- A bounded game's bound is non-negative. -/
theorem
  bound_nonneg
    (player  : P)
    {bound   : ℝ}
    (game    : Game I)
    (bounded : game.Bounded bound)
  :
    0 ≤ bound
  :=
    (abs_nonneg _).trans (game.abs_value_le Strategy.uniform player bounded)

/-- Below `game`, an edge's counterfactual value is the reward bound times its infoset's mass, at most. -/
def
  Dominated
    (strategy : Strategy I)
    (player   : P)
    (bound    : ℝ)
    (info     : I)
    (edge     : Menu info)
    (game     : Game I)
  :
    Prop
  :=
    game.Bounded bound →
    ∀ reach,
    0 ≤ reach →
    |game.counterfactual strategy player reach info edge| ≤ bound * game.mass strategy player reach info

/-- A counterfactual value is bounded by the reward bound times its infoset's mass. -/
theorem
  dominated
    (strategy : Strategy I)
    (player   : P)
    (bound    : ℝ)
    (info     : I)
    (edge     : Menu info)
    (game     : Game I)
  :
    game.Dominated strategy player bound info edge
  :=
    info_induction
      (motive := fun player game => game.Dominated strategy player bound info edge)
      (leaf := fun _ _ _ _ => by simp [gather, mass])
      (roll := fun odds _ previous bounded _ semipos => by
        rw [
          counterfactual,
          mass,
          gather_roll,
          gather_roll,
          Finset.sum_apply
        ]
        exact Weights.abs_sum_le_mul_sum _ _ bound fun e =>
          previous e (bounded e) _ (mul_nonneg semipos (odds.density_nonneg e)))
      (self := fun child previous bounded reach semipos => by
        have here : |reach * (child edge).value strategy (Info.player info)| ≤ bound * reach := by
          rw [abs_mul, abs_of_nonneg semipos, mul_comm]
          exact mul_le_mul_of_nonneg_right (abs_value_le strategy _ (child edge) (bounded edge)) semipos
        rw [
          counterfactual,
          mass,
          gather_self,
          gather_self,
          Pi.add_apply,
          Finset.sum_apply,
          mul_add
        ]
        exact (abs_add_le _ _).trans
          (add_le_add here (Weights.abs_sum_le_mul_sum _ _ bound fun a => previous a (bounded a) reach semipos)))
      (mine := fun _ child moved previous bounded reach semipos => by
        rw [
          counterfactual,
          mass,
          gather_mine moved,
          gather_mine moved,
          Finset.sum_apply
        ]
        exact Weights.abs_sum_le_mul_sum _ _ bound fun a => previous a (bounded a) reach semipos)
      (them := fun node child distinct previous bounded reach semipos => by
        rw [
          counterfactual,
          mass,
          gather_them distinct,
          gather_them distinct,
          Finset.sum_apply
        ]
        exact Weights.abs_sum_le_mul_sum _ _ bound fun a =>
          previous a (bounded a) _ (mul_nonneg semipos ((strategy node).density_nonneg a)))
      player
      game

end Game
