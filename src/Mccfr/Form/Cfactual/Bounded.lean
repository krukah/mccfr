import Mccfr.Form.Induction
import Mccfr.Simplex.DotProduct
import Mccfr.Form.Cfactual
import Mccfr.Form.Cfactual.Mass
namespace Form

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]

/-- Every ending pays within `bound` of zero. -/
def
  Bounded
    (bound : ℝ)
    (game  : Form I)
  :
    Prop
  :=
    match game with
    | ending payoff =>
      |payoff| ≤ bound
    | chance _ child =>
      ∀ e, (child e).Bounded bound
    | choice _ child =>
      ∀ a, (child a).Bounded bound

/-- A bounded game's value is bounded, whatever the strategy. -/
theorem
  abs_value_le
    (strategy : Strategy I)
    (seat     : Seat)
    {bound    : ℝ}
    (game     : Form I)
    (bounded  : game.Bounded bound)
  :
    |game.value strategy seat| ≤ bound
  :=
    by
    induction game with
    | ending payoff =>
      rw [
        value,
        Seat.abs_share
      ]
      exact bounded
    | chance odds child previous =>
      exact odds.abs_dotProduct_le_of_forall_abs_le fun e => previous e (bounded e)
    | choice info child previous =>
      exact (strategy info).abs_dotProduct_le_of_forall_abs_le fun a => previous a (bounded a)

/-- Below `game`, an edge's counterfactual value is the payoff bound times its infoset's mass, at most. -/
def
  Dominated
    [DecidableEq I]
    (strategy : Strategy I)
    (seat     : Seat)
    (bound    : ℝ)
    (info     : I)
    (edge     : Menu info)
    (game     : Form I)
  :
    Prop
  :=
    game.Bounded bound →
    ∀ reach,
    0 ≤ reach →
    |game.cfactual strategy seat reach info edge| ≤ bound * game.mass strategy seat reach info

variable
  [DecidableEq I]
  {strategy : Strategy I}
  {bound    : ℝ}
  {info     : I}
  {edge     : Menu info}

theorem
  dominated_ending
    {seat     : Seat}
    (payoff   : ℝ)
  :
    (ending payoff).Dominated strategy seat bound info edge
  :=
    by
    intro _ _ _
    simp [
      cfactual,
      mass
    ]

theorem
  dominated_chance
    {seat     : Seat}
    (odds     : Simplex E)
    (child    : E → Form I)
    (previous : ∀ e, (child e).Dominated strategy seat bound info edge)
  :
    (chance odds child).Dominated strategy seat bound info edge
  :=
    by
    intro bounded reach semipos
    rw [
      cfactual_chance,
      mass_chance
    ]
    exact Weights.abs_sum_le_mul_sum _ _ bound fun e =>
      previous e (bounded e) _ (mul_nonneg semipos (odds.density_nonneg e))

/-- At its own node, the edge's value adds the others' reach times what the edge leads to. -/
theorem
  dominated_self
    (child    : Menu info → Form I)
    (previous : ∀ a, (child a).Dominated strategy (Info.seat info) bound info edge)
  :
    (choice info child).Dominated strategy (Info.seat info) bound info edge
  :=
    by
    intro bounded reach semipos
    have here : |reach * (child edge).value strategy (Info.seat info)| ≤ bound * reach := by
      rw [
        abs_mul,
        abs_of_nonneg semipos,
        mul_comm
      ]
      exact mul_le_mul_of_nonneg_right (abs_value_le strategy _ (child edge) (bounded edge)) semipos
    rw [
      cfactual_self,
      mass_self,
      mul_add
    ]
    exact (abs_add_le _ _).trans
      (add_le_add here (Weights.abs_sum_le_mul_sum _ _ bound fun a => previous a (bounded a) reach semipos))

theorem
  dominated_myturn
    (node     : I)
    (child    : Menu node → Form I)
    (moved    : info ≠ node)
    (previous : ∀ a, (child a).Dominated strategy (Info.seat node) bound info edge)
  :
    (choice node child).Dominated strategy (Info.seat node) bound info edge
  :=
    by
    intro bounded reach semipos
    rw [
      cfactual_myturn strategy reach info edge child moved,
      mass_myturn     strategy reach info      child moved
    ]
    exact Weights.abs_sum_le_mul_sum _ _ bound fun a => previous a (bounded a) reach semipos

theorem
  dominated_urturn
    {seat     : Seat}
    (node     : I)
    (child    : Menu node → Form I)
    (distinct : Info.seat node ≠ seat)
    (previous : ∀ a, (child a).Dominated strategy seat bound info edge)
  :
    (choice node child).Dominated strategy seat bound info edge
  :=
    by
    intro bounded reach semipos
    rw [
      cfactual_urturn strategy reach info edge child distinct,
      mass_urturn     strategy reach info      child distinct
    ]
    exact Weights.abs_sum_le_mul_sum _ _ bound fun a =>
      previous a (bounded a) _ (mul_nonneg semipos ((strategy node).density_nonneg a))

/-- A counterfactual value is bounded by the payoff bound times its infoset's mass. -/
theorem
  abs_cfactual_le
    (strategy : Strategy I)
    (seat     : Seat)
    {bound    : ℝ}
    (info     : I)
    (edge     : Menu info)
    (game     : Form I)
    (bounded  : game.Bounded bound)
  :
    ∀ reach,
    0 ≤ reach →
    |game.cfactual strategy seat reach info edge| ≤ bound * game.mass strategy seat reach info
  :=
    info_induction
      (motive := fun seat game => game.Dominated strategy seat bound info edge)
      dominated_ending
      dominated_chance
      dominated_self
      dominated_myturn
      dominated_urturn
      seat
      game
      bounded

end Form
