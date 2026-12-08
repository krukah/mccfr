import Mccfr.Game.Induction
import Mccfr.Game.Leaves
import Mccfr.Simplex.DotProduct
import Mccfr.Game.Counterfactual
import Mccfr.Game.Counterfactual.Mass
import Mccfr.Strategy.Uniform
namespace Game

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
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
    by
    induction game with
    | leaf reward =>
      exact fun player => (bounded player).trans widened
    | roll odds child previous =>
      exact fun e => previous e (bounded e)
    | move info child previous =>
      exact fun a => previous a (bounded a)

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
    by
    induction game with
    | leaf reward =>
      exact bounded player
    | roll odds child previous =>
      exact odds.abs_dotProduct_le_of_forall_abs_le fun e => previous e (bounded e)
    | move info child previous =>
      exact (strategy info).abs_dotProduct_le_of_forall_abs_le fun a => previous a (bounded a)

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
    [DecidableEq I]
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

variable
  [DecidableEq I]
  {strategy : Strategy I}
  {bound    : ℝ}
  {info     : I}
  {edge     : Menu info}

theorem
  dominated_leaf
    {player : P}
    (reward : P → ℝ)
  :
    (leaf reward).Dominated strategy player bound info edge
  :=
    by
    intro _ _ _
    simp [
      counterfactual,
      mass
    ]

theorem
  dominated_roll
    {player   : P}
    (odds     : Simplex E)
    (child    : E → Game I)
    (previous : ∀ e, (child e).Dominated strategy player bound info edge)
  :
    (roll odds child).Dominated strategy player bound info edge
  :=
    by
    intro bounded reach semipos
    rw [
      counterfactual_roll,
      mass_roll
    ]
    exact Weights.abs_sum_le_mul_sum _ _ bound fun e =>
      previous e (bounded e) _ (mul_nonneg semipos (odds.density_nonneg e))

/-- At its own node, the edge's value adds the others' reach times what the edge leads to. -/
theorem
  dominated_self
    (child    : Menu info → Game I)
    (previous : ∀ a, (child a).Dominated strategy (Info.player info) bound info edge)
  :
    (move info child).Dominated strategy (Info.player info) bound info edge
  :=
    by
    intro bounded reach semipos
    have here : |reach * (child edge).value strategy (Info.player info)| ≤ bound * reach := by
      rw [
        abs_mul,
        abs_of_nonneg semipos,
        mul_comm
      ]
      exact mul_le_mul_of_nonneg_right (abs_value_le strategy _ (child edge) (bounded edge)) semipos
    rw [
      counterfactual_self,
      mass_self,
      mul_add
    ]
    exact (abs_add_le _ _).trans
      (add_le_add here (Weights.abs_sum_le_mul_sum _ _ bound fun a => previous a (bounded a) reach semipos))

theorem
  dominated_mine
    (node     : I)
    (child    : Menu node → Game I)
    (moved    : info ≠ node)
    (previous : ∀ a, (child a).Dominated strategy (Info.player node) bound info edge)
  :
    (move node child).Dominated strategy (Info.player node) bound info edge
  :=
    by
    intro bounded reach semipos
    rw [
      counterfactual_mine strategy reach info edge child moved,
      mass_mine     strategy reach info      child moved
    ]
    exact Weights.abs_sum_le_mul_sum _ _ bound fun a => previous a (bounded a) reach semipos

theorem
  dominated_them
    {player   : P}
    (node     : I)
    (child    : Menu node → Game I)
    (distinct : Info.player node ≠ player)
    (previous : ∀ a, (child a).Dominated strategy player bound info edge)
  :
    (move node child).Dominated strategy player bound info edge
  :=
    by
    intro bounded reach semipos
    rw [
      counterfactual_them strategy reach info edge child distinct,
      mass_them     strategy reach info      child distinct
    ]
    exact Weights.abs_sum_le_mul_sum _ _ bound fun a =>
      previous a (bounded a) _ (mul_nonneg semipos ((strategy node).density_nonneg a))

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
      dominated_leaf
      dominated_roll
      dominated_self
      dominated_mine
      dominated_them
      player
      game

end Game
