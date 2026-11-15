import Mccfr.Simplex.DotProduct
import Mccfr.State.Spec.CfrGame.Cfactual
import Mccfr.State.Spec.CfrGame.Mass
namespace CfrGame

variable
  {Info : Type*}
  {Edge : Type*}
  [CfrEdge Edge]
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
  value_abs_le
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
      exact odds.abs_dotProduct_le fun e => previous e (bounded e)
    | choice info child previous =>
      exact (strategy info).abs_dotProduct_le fun a => previous a (bounded a)

/-- A counterfactual value is bounded by the payoff bound times its infoset's mass. -/
theorem
  cfactual_abs_le
    [DecidableEq Info]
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
    by
    induction game with
    | ending _ =>
      intro _ _
      simp [cfactual, mass]
    | chance odds child previous =>
      intro other semipos
      simp only [cfactual, mass, Finset.sum_apply]
      exact abs_sum_le _ _ bound fun e => previous e (bounded e) _ (mul_nonneg semipos (odds.semipos e))
    | choice node child previous =>
      intro other semipos
      by_cases owned : CfrInfo.seat node = seat
      · subst owned
        simp only [cfactual, mass, ↓reduceIte, Pi.add_apply, Finset.sum_apply, mul_add]
        refine (abs_add_le _ _).trans (add_le_add ?_ (abs_sum_le _ _ bound fun a => previous a (bounded a) _ semipos))
        by_cases same : info = node
        · subst same
          rw [Pi.single_eq_same, Pi.single_eq_same, abs_mul, abs_of_nonneg semipos, mul_comm]
          exact mul_le_mul_of_nonneg_right (value_abs_le strategy _ (child edge) (bounded edge)) semipos
        · simp [Pi.single_eq_of_ne same]
      · simp only [cfactual, mass, owned, ↓reduceIte, Finset.sum_apply]
        refine abs_sum_le _ _ bound fun a => previous a (bounded a) _ ?_
        exact mul_nonneg semipos ((strategy node).semipos a)

end CfrGame
