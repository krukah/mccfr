import Mccfr.State.Spec.CfrGame.Induction
import Mccfr.Simplex.DotProduct
import Mccfr.State.Spec.CfrGame.Cfactual
import Mccfr.State.Spec.CfrGame.Mass
namespace CfrGame

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]

/-- Every ending pays within `bound` of zero. -/
def
  Bounded
    (bound : ℝ)
    (game  : CfrGame Info)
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
    (strategy : Strategy Info)
    (seat     : Fin 2)
    {bound    : ℝ}
    (game     : CfrGame Info)
    (bounded  : game.Bounded bound)
  :
    |game.value strategy seat| ≤ bound
  :=
    by
    induction game with
    | ending payoff =>
      unfold value
      split_ifs
      · exact bounded
      · rwa [abs_neg]
    | chance odds child previous =>
      exact odds.abs_dotProduct_le_of_forall_abs_le fun e => previous e (bounded e)
    | choice info child previous =>
      exact (strategy info).abs_dotProduct_le_of_forall_abs_le fun a => previous a (bounded a)

/-- Below `game`, an edge's counterfactual value is the payoff bound times its infoset's mass, at most. -/
def
  Weighed
    [DecidableEq Info]
    (strategy : Strategy Info)
    (seat     : Fin 2)
    (bound    : ℝ)
    (info     : Info)
    (edge     : Menu info)
    (game     : CfrGame Info)
  :
    Prop
  :=
    game.Bounded bound →
    ∀ other,
    0 ≤ other →
    |game.cfactual strategy seat other info edge| ≤ bound * game.mass strategy seat other info

variable
  [DecidableEq Info]
  {strategy : Strategy Info}
  {bound    : ℝ}
  {info     : Info}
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
    (odds     : Simplex Edge)
    (child    : Edge → CfrGame Info)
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
    (child    : Menu info → CfrGame Info)
    (previous : ∀ a, (child a).Weighed strategy (CfrInfo.seat info) bound info edge)
  :
    (choice info child).Weighed strategy (CfrInfo.seat info) bound info edge
  :=
    by
    intro bounded other semipos
    have here : |other * (child edge).value strategy (CfrInfo.seat info)| ≤ bound * other := by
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
  weighed_owned
    (node     : Info)
    (child    : Menu node → CfrGame Info)
    (moved    : info ≠ node)
    (previous : ∀ a, (child a).Weighed strategy (CfrInfo.seat node) bound info edge)
  :
    (choice node child).Weighed strategy (CfrInfo.seat node) bound info edge
  :=
    by
    intro bounded other semipos
    rw [
      cfactual_owned strategy other info edge child moved,
      mass_owned     strategy other info      child moved
    ]
    exact abs_sum_le_mul_sum _ _ bound fun a => previous a (bounded a) other semipos

theorem
  weighed_other
    {seat     : Fin 2}
    (node     : Info)
    (child    : Menu node → CfrGame Info)
    (distinct : CfrInfo.seat node ≠ seat)
    (previous : ∀ a, (child a).Weighed strategy seat bound info edge)
  :
    (choice node child).Weighed strategy seat bound info edge
  :=
    by
    intro bounded other semipos
    rw [
      cfactual_other strategy other info edge child distinct,
      mass_other     strategy other info      child distinct
    ]
    exact abs_sum_le_mul_sum _ _ bound fun a =>
      previous a (bounded a) _ (mul_nonneg semipos ((strategy node).density_nonneg a))

theorem
  weighed_mine
    (node     : Info)
    (child    : Menu node → CfrGame Info)
    (previous : ∀ a, (child a).Weighed strategy (CfrInfo.seat node) bound info edge)
  :
    (choice node child).Weighed strategy (CfrInfo.seat node) bound info edge
  :=
    by
    by_cases same : info = node
    · subst same
      exact weighed_self child previous
    · exact weighed_owned node child same previous

/-- A counterfactual value is bounded by the payoff bound times its infoset's mass. -/
theorem
  abs_cfactual_le
    (strategy : Strategy Info)
    (seat     : Fin 2)
    {bound    : ℝ}
    (info     : Info)
    (edge     : Menu info)
    (game     : CfrGame Info)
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
      weighed_other
      seat
      game
      bounded

end CfrGame
