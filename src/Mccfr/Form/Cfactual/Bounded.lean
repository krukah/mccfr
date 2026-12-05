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
    (seat     : Fin 2)
    {bound    : ℝ}
    (game     : Form I)
    (bounded  : game.Bounded bound)
  :
    |game.value strategy seat| ≤ bound
  :=
    by
    induction game with
    | ending payoff =>
      simp only [value]
      split_ifs
      · exact bounded
      · rw [abs_neg]
        exact bounded
    | chance odds child previous =>
      exact odds.abs_dotProduct_le_of_forall_abs_le fun e => previous e (bounded e)
    | choice info child previous =>
      exact (strategy info).abs_dotProduct_le_of_forall_abs_le fun a => previous a (bounded a)

/-- Below `game`, an edge's counterfactual value is the payoff bound times its infoset's mass, at most. -/
def
  Weighed
    [DecidableEq I]
    (strategy : Strategy I)
    (seat     : Fin 2)
    (bound    : ℝ)
    (info     : I)
    (edge     : Menu info)
    (game     : Form I)
  :
    Prop
  :=
    game.Bounded bound →
    ∀ other,
    0 ≤ other →
    |game.cfactual strategy seat other info edge| ≤ bound * game.mass strategy seat other info

variable
  [DecidableEq I]
  {strategy : Strategy I}
  {bound    : ℝ}
  {info     : I}
  {edge     : Menu info}

theorem
  weighed_ending
    {seat     : Fin 2}
    (payoff   : ℝ)
  :
    (ending payoff).Weighed strategy seat bound info edge
  :=
    by
    intro _ _ _
    simp [
      cfactual,
      mass
    ]

theorem
  weighed_chance
    {seat     : Fin 2}
    (odds     : Simplex E)
    (child    : E → Form I)
    (previous : ∀ e, (child e).Weighed strategy seat bound info edge)
  :
    (chance odds child).Weighed strategy seat bound info edge
  :=
    by
    intro bounded other semipos
    rw [
      cfactual_chance,
      mass_chance
    ]
    exact abs_sum_le_mul_sum _ _ bound fun e => previous e (bounded e) _ (mul_nonneg semipos (odds.density_nonneg e))

/-- At its own node, the edge's value adds the others' reach times what the edge leads to. -/
theorem
  weighed_self
    (child    : Menu info → Form I)
    (previous : ∀ a, (child a).Weighed strategy (Info.seat info) bound info edge)
  :
    (choice info child).Weighed strategy (Info.seat info) bound info edge
  :=
    by
    intro bounded other semipos
    have here : |other * (child edge).value strategy (Info.seat info)| ≤ bound * other := by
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
      (add_le_add here (abs_sum_le_mul_sum _ _ bound fun a => previous a (bounded a) other semipos))

theorem
  weighed_myturn
    (node     : I)
    (child    : Menu node → Form I)
    (moved    : info ≠ node)
    (previous : ∀ a, (child a).Weighed strategy (Info.seat node) bound info edge)
  :
    (choice node child).Weighed strategy (Info.seat node) bound info edge
  :=
    by
    intro bounded other semipos
    rw [
      cfactual_myturn strategy other info edge child moved,
      mass_myturn     strategy other info      child moved
    ]
    exact abs_sum_le_mul_sum _ _ bound fun a => previous a (bounded a) other semipos

theorem
  weighed_urturn
    {seat     : Fin 2}
    (node     : I)
    (child    : Menu node → Form I)
    (distinct : Info.seat node ≠ seat)
    (previous : ∀ a, (child a).Weighed strategy seat bound info edge)
  :
    (choice node child).Weighed strategy seat bound info edge
  :=
    by
    intro bounded other semipos
    rw [
      cfactual_urturn strategy other info edge child distinct,
      mass_urturn     strategy other info      child distinct
    ]
    exact abs_sum_le_mul_sum _ _ bound fun a =>
      previous a (bounded a) _ (mul_nonneg semipos ((strategy node).density_nonneg a))

theorem
  weighed_mine
    (node     : I)
    (child    : Menu node → Form I)
    (previous : ∀ a, (child a).Weighed strategy (Info.seat node) bound info edge)
  :
    (choice node child).Weighed strategy (Info.seat node) bound info edge
  :=
    by
    by_cases same : info = node
    · obtain rfl := same
      exact weighed_self child previous
    · exact weighed_myturn node child same previous

/-- A counterfactual value is bounded by the payoff bound times its infoset's mass. -/
theorem
  abs_cfactual_le
    (strategy : Strategy I)
    (seat     : Fin 2)
    {bound    : ℝ}
    (info     : I)
    (edge     : Menu info)
    (game     : Form I)
    (bounded  : game.Bounded bound)
  :
    ∀ other,
    0 ≤ other →
    |game.cfactual strategy seat other info edge| ≤ bound * game.mass strategy seat other info
  :=
    seat_induction
      (motive := fun seat game => game.Weighed strategy seat bound info edge)
      weighed_ending
      weighed_chance
      weighed_mine
      weighed_urturn
      seat
      game
      bounded

end Form
