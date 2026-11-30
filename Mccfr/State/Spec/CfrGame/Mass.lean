import Mccfr.State.Spec.CfrGame.Recall
import Mccfr.State.Spec.CfrGame.Weighted
import Mccfr.State.Steps.Choice.Suffix
import Mccfr.Strategy
namespace CfrGame

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]
  [DecidableEq Info]

/-- At `seat`'s infosets: how often the others reach it, summed over its nodes. -/
noncomputable def
  mass
    (strategy : Strategy Info)
    (seat     : Fin 2)
    (other    : ℝ)
    (game     : CfrGame Info)
  :
    Info → ℝ
  :=
    match game with
    | ending _ =>
      0
    | chance odds child =>
      ∑ e, (child e).mass strategy seat (other * odds.density e)
    | choice info child =>
      if CfrInfo.seat info = seat
      then
        Pi.single info other +
        ∑ a, (child a).mass strategy seat other
      else
        ∑ a, (child a).mass strategy seat (other * (strategy info).density a)

/-- Below a node, an infoset whose past does not extend what its seat has seen is never reached. -/
theorem
  mass_of_not_suffix
    (strategy : Strategy Info)
    (seat     : Fin 2)
    (past     : Info → List (Choice Info))
    (info     : Info)
    (game     : CfrGame Info)
  :
    ∀ seen other,
    game.Recall past seen →
    ¬ seen seat <:+ past info →
    game.mass strategy seat other info = 0
  :=
    by
    induction game with
    | ending _ =>
      intro _ _ _ _
      rfl
    | chance odds child previous =>
      intro seen other below apart
      simp only [mass, Finset.sum_apply]
      exact Finset.sum_eq_zero fun e _ => previous e seen _ (below e) apart
    | choice node child previous =>
      intro seen other ⟨recalled, below⟩ apart
      by_cases owned : CfrInfo.seat node = seat
      · subst owned
        have moved : info ≠ node := by
          rintro rfl
          exact apart (recalled ▸ List.suffix_refl _)
        have deeper : ∀ a, (child a).mass strategy (CfrInfo.seat node) other info = 0 := by
          intro a
          apply previous a _ other (below a)
          rw [Function.update_self, ← recalled]
          exact fun longer => apart ((List.suffix_cons _ _).trans longer)
        simp [mass, Pi.single_eq_of_ne moved, deeper]
      · simp only [mass, owned, ↓reduceIte, Finset.sum_apply]
        refine Finset.sum_eq_zero fun a _ => previous a _ _ (below a) ?_
        rwa [Function.update_of_ne (Ne.symm owned)]

/-- Perfect recall: an infoset's nodes below any node are reached at most as often as that node. -/
theorem
  mass_le
    (strategy : Strategy Info)
    (seat     : Fin 2)
    (past     : Info → List (Choice Info))
    (info     : Info)
    (game     : CfrGame Info)
  :
    ∀ seen other,
    0 ≤ other →
    game.Recall past seen →
    game.mass strategy seat other info ≤ other
  :=
    by
    induction game with
    | ending _ =>
      intro _ _ semipos _
      exact semipos
    | chance odds child previous =>
      intro seen other semipos below
      simp only [mass, Finset.sum_apply]
      refine sum_le_weighted odds _ other fun e => ?_
      exact previous e seen _ (mul_nonneg semipos (odds.semipos e)) (below e)
    | choice node child previous =>
      intro seen other semipos ⟨recalled, below⟩
      by_cases owned : CfrInfo.seat node = seat
      · subst owned
        have dead := fun a apart => mass_of_not_suffix strategy _ past info (child a) _ other (below a)
          (by rwa [Function.update_self])
        by_cases same : info = node
        · subst same
          have empty := fun a => dead a fun longer => by simpa using longer.length_le
          simp [mass, empty]
        · have each := fun a => previous a _ other semipos (below a)
          have rest := sum_le_of_unique _ _ other (fun _ _ => Choice.eq_of_suffix) each dead semipos
          simpa [mass, Pi.single_eq_of_ne same] using rest
      · simp only [mass, owned, ↓reduceIte, Finset.sum_apply]
        refine sum_le_weighted (strategy node) _ other fun a => ?_
        exact previous a _ _ (mul_nonneg semipos ((strategy node).semipos a)) (below a)

end CfrGame
