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

/-- At a chance node, mass passes to the children, scaled by the odds. -/
theorem
  mass_chance
    (strategy : Strategy Info)
    (seat     : Fin 2)
    (other    : ℝ)
    (info     : Info)
    (odds     : Simplex Edge)
    (child    : Edge → CfrGame Info)
  :
    (chance odds child).mass strategy seat other info =
    ∑ e, (child e).mass strategy seat (other * odds.density e) info
  :=
    by
    simp [mass]

/-- At its own node, mass is the others' reach, plus what lies below. -/
theorem
  mass_self
    (strategy : Strategy Info)
    (other    : ℝ)
    (node     : Info)
    (child    : Menu node → CfrGame Info)
  :
    (choice node child).mass strategy (CfrInfo.seat node) other node =
    other + ∑ a, (child a).mass strategy (CfrInfo.seat node) other node
  :=
    by
    simp [mass]

/-- At a node the seat owns, another infoset's mass is its children's. -/
theorem
  mass_owned
    (strategy : Strategy Info)
    (other    : ℝ)
    {info     : Info}
    {node     : Info}
    (child    : Menu node → CfrGame Info)
    (moved    : info ≠ node)
  :
    (choice node child).mass strategy (CfrInfo.seat node) other info =
    ∑ a, (child a).mass strategy (CfrInfo.seat node) other info
  :=
    by
    simp [
      mass,
      Pi.single_eq_of_ne moved
    ]

/-- At a node the seat does not own, mass passes to the children, scaled by the strategy. -/
theorem
  mass_other
    (strategy : Strategy Info)
    {seat     : Fin 2}
    (other    : ℝ)
    (info     : Info)
    {node     : Info}
    (child    : Menu node → CfrGame Info)
    (distinct : CfrInfo.seat node ≠ seat)
  :
    (choice node child).mass strategy seat other info =
    ∑ a, (child a).mass strategy seat (other * (strategy node).density a) info
  :=
    by
    simp [
      mass,
      distinct
    ]

/-- Below `game`, `info` is never reached once its past stops extending what its seat has seen. -/
def
  Unseen
    (strategy : Strategy Info)
    (seat     : Fin 2)
    (past     : Info → List (Choice Info))
    (info     : Info)
    (game     : CfrGame Info)
  :
    Prop
  :=
    ∀ seen other,
    game.Recall past seen →
    ¬ seen seat <:+ past info →
    game.mass strategy seat other info = 0

theorem
  unseen_chance
    {strategy : Strategy Info}
    {seat     : Fin 2}
    {past     : Info → List (Choice Info)}
    {info     : Info}
    (odds     : Simplex Edge)
    (child    : Edge → CfrGame Info)
    (previous : ∀ e, (child e).Unseen strategy seat past info)
  :
    (chance odds child).Unseen strategy seat past info
  :=
    by
    intro seen other below apart
    rw [mass_chance]
    exact Finset.sum_eq_zero fun e _ => previous e seen _ (below e) apart

theorem
  unseen_owned
    {strategy : Strategy Info}
    {past     : Info → List (Choice Info)}
    {info     : Info}
    (node     : Info)
    (child    : Menu node → CfrGame Info)
    (previous : ∀ a, (child a).Unseen strategy (CfrInfo.seat node) past info)
  :
    (choice node child).Unseen strategy (CfrInfo.seat node) past info
  :=
    by
    intro seen other ⟨recalled, below⟩ apart
    have moved   : info ≠ node := fun same => apart (by simp [same, recalled])
    have shorter : ∀ a, ¬ (⟨node, a⟩ :: seen (CfrInfo.seat node)) <:+ past info :=
      fun _ longer => apart ((List.suffix_cons _ _).trans longer)
    rw [mass_owned strategy other child moved]
    exact Finset.sum_eq_zero fun a _ => previous a _ other (below a) (by simpa [recalled] using shorter a)

theorem
  unseen_other
    {strategy : Strategy Info}
    {seat     : Fin 2}
    {past     : Info → List (Choice Info)}
    {info     : Info}
    (node     : Info)
    (child    : Menu node → CfrGame Info)
    (distinct : CfrInfo.seat node ≠ seat)
    (previous : ∀ a, (child a).Unseen strategy seat past info)
  :
    (choice node child).Unseen strategy seat past info
  :=
    by
    intro seen other ⟨_, below⟩ apart
    have kept := fun a => (Function.update_of_ne (Ne.symm distinct) (⟨node, a⟩ :: past node) seen).symm
    rw [mass_other strategy other info child distinct]
    exact Finset.sum_eq_zero fun a _ => previous a _ _ (below a) (kept a ▸ apart)

/-- Below a node, an infoset whose past does not extend what its seat has seen is never reached. -/
theorem
  mass_of_not_suffix
    (strategy : Strategy Info)
    (seat     : Fin 2)
    (past     : Info → List (Choice Info))
    (info     : Info)
    (game     : CfrGame Info)
  :
    game.Unseen strategy seat past info
  :=
    by
    induction game with
    | ending _ =>
      exact fun _ _ _ _ => rfl
    | chance odds child previous =>
      exact unseen_chance odds child previous
    | choice node child previous =>
      by_cases owned : CfrInfo.seat node = seat
      · exact owned ▸ unseen_owned node child (owned ▸ previous)
      · exact unseen_other node child owned previous

/-- Below `game`, `info`'s nodes are reached at most as often as `game` is. -/
def
  Capped
    (strategy : Strategy Info)
    (seat     : Fin 2)
    (past     : Info → List (Choice Info))
    (info     : Info)
    (game     : CfrGame Info)
  :
    Prop
  :=
    ∀ seen other,
    0 ≤ other →
    game.Recall past seen →
    game.mass strategy seat other info ≤ other

theorem
  capped_chance
    {strategy : Strategy Info}
    {seat     : Fin 2}
    {past     : Info → List (Choice Info)}
    {info     : Info}
    (odds     : Simplex Edge)
    (child    : Edge → CfrGame Info)
    (previous : ∀ e, (child e).Capped strategy seat past info)
  :
    (chance odds child).Capped strategy seat past info
  :=
    by
    intro seen other semipos below
    rw [mass_chance]
    exact sum_le_weighted odds _ other fun e => previous e seen _ (mul_nonneg semipos (odds.semipos e)) (below e)

/-- At its own infoset, recall leaves nothing below to reach it again. -/
theorem
  capped_self
    {strategy : Strategy Info}
    {past     : Info → List (Choice Info)}
    (node     : Info)
    (child    : Menu node → CfrGame Info)
  :
    (choice node child).Capped strategy (CfrInfo.seat node) past node
  :=
    by
    intro seen other _ ⟨recalled, below⟩
    have empty : ∀ a, (child a).mass strategy (CfrInfo.seat node) other node = 0 := by
      intro a
      apply mass_of_not_suffix strategy _ past node (child a) _ other (below a)
      rw [Function.update_self, ← recalled]
      exact fun longer => by simpa [recalled] using longer.length_le
    simp [
      mass_self,
      empty
    ]

theorem
  capped_owned
    {strategy : Strategy Info}
    {past     : Info → List (Choice Info)}
    {info     : Info}
    (node     : Info)
    (child    : Menu node → CfrGame Info)
    (moved    : info ≠ node)
    (previous : ∀ a, (child a).Capped strategy (CfrInfo.seat node) past info)
  :
    (choice node child).Capped strategy (CfrInfo.seat node) past info
  :=
    by
    intro seen other semipos ⟨_, below⟩
    have dead := fun a apart => mass_of_not_suffix strategy _ past info (child a) _ other (below a)
      (by rwa [Function.update_self])
    rw [mass_owned strategy other child moved]
    exact sum_le_of_unique _ _ other (fun _ _ => Choice.eq_of_suffix) (fun a => previous a _ other semipos (below a))
      dead semipos

theorem
  capped_other
    {strategy : Strategy Info}
    {seat     : Fin 2}
    {past     : Info → List (Choice Info)}
    {info     : Info}
    (node     : Info)
    (child    : Menu node → CfrGame Info)
    (distinct : CfrInfo.seat node ≠ seat)
    (previous : ∀ a, (child a).Capped strategy seat past info)
  :
    (choice node child).Capped strategy seat past info
  :=
    by
    intro seen other semipos ⟨_, below⟩
    rw [mass_other strategy other info child distinct]
    exact sum_le_weighted (strategy node) _ other fun a =>
      previous a _ _ (mul_nonneg semipos ((strategy node).semipos a)) (below a)

/-- Perfect recall: an infoset's nodes below any node are reached at most as often as that node. -/
theorem
  mass_le
    (strategy : Strategy Info)
    (seat     : Fin 2)
    (past     : Info → List (Choice Info))
    (info     : Info)
    (game     : CfrGame Info)
  :
    game.Capped strategy seat past info
  :=
    by
    induction game with
    | ending _ =>
      exact fun _ _ semipos _ => semipos
    | chance odds child previous =>
      exact capped_chance odds child previous
    | choice node child previous =>
      by_cases owned : CfrInfo.seat node = seat
      · subst owned
        by_cases same : info = node
        · subst same
          exact capped_self info child
        · exact capped_owned node child same previous
      · exact capped_other node child owned previous

end CfrGame
