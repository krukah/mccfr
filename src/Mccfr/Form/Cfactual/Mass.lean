import Mccfr.Form.Induction
import Mccfr.Form.Recall
import Mccfr.Form.Weighted
import Mccfr.Choice.Suffix
import Mccfr.Strategy
namespace Form

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]
  [DecidableEq I]

/-- At `seat`'s infosets: how often the others reach it, summed over its nodes. -/
noncomputable def
  mass
    (strategy : Strategy I)
    (seat     : Fin 2)
    (other    : ℝ)
    (game     : Form I)
  :
    I → ℝ
  :=
    match game with
    | ending _ =>
      0
    | chance odds child =>
      ∑ e, (child e).mass strategy seat (other * odds.density e)
    | choice info child =>
      if Info.seat info = seat
      then
        Pi.single info other +
        ∑ a, (child a).mass strategy seat other
      else
        ∑ a, (child a).mass strategy seat (other * (strategy info).density a)

/-- At a chance node, mass passes to the children, scaled by the odds. -/
theorem
  mass_chance
    (strategy : Strategy I)
    (seat     : Fin 2)
    (other    : ℝ)
    (info     : I)
    (odds     : Simplex E)
    (child    : E → Form I)
  :
    (chance odds child).mass strategy seat other info =
    ∑ e, (child e).mass strategy seat (other * odds.density e) info
  :=
    by
    simp [mass]

/-- At its own node, mass is the others' reach, plus what lies below. -/
theorem
  mass_self
    (strategy : Strategy I)
    (other    : ℝ)
    (node     : I)
    (child    : Menu node → Form I)
  :
    (choice node child).mass strategy (Info.seat node) other node =
    other + ∑ a, (child a).mass strategy (Info.seat node) other node
  :=
    by
    simp [mass]

/-- At a node the seat owns, another infoset's mass is its children's. -/
theorem
  mass_myturn
    (strategy : Strategy I)
    (other    : ℝ)
    (info     : I)
    {node     : I}
    (child    : Menu node → Form I)
    (moved    : info ≠ node)
  :
    (choice node child).mass strategy (Info.seat node) other info =
    ∑ a, (child a).mass strategy (Info.seat node) other info
  :=
    by
    simp [
      mass,
      Pi.single_eq_of_ne moved
    ]

/-- At a node the seat does not own, mass passes to the children, scaled by the strategy. -/
theorem
  mass_urturn
    (strategy : Strategy I)
    {seat     : Fin 2}
    (other    : ℝ)
    (info     : I)
    {node     : I}
    (child    : Menu node → Form I)
    (distinct : Info.seat node ≠ seat)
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
    (strategy : Strategy I)
    (seat     : Fin 2)
    (past     : I → List (Choice I))
    (info     : I)
    (game     : Form I)
  :
    Prop
  :=
    ∀ seen other,
    game.Recalls past seen →
    ¬ seen seat <:+ past info →
    game.mass strategy seat other info = 0

theorem
  unseen_chance
    {strategy : Strategy I}
    {seat     : Fin 2}
    {past     : I → List (Choice I)}
    {info     : I}
    (odds     : Simplex E)
    (child    : E → Form I)
    (previous : ∀ e, (child e).Unseen strategy seat past info)
  :
    (chance odds child).Unseen strategy seat past info
  :=
    by
    intro seen other below apart
    rw [mass_chance]
    exact Finset.sum_eq_zero fun e _ => previous e seen _ (below e) apart

theorem
  unseen_myturn
    {strategy : Strategy I}
    {past     : I → List (Choice I)}
    {info     : I}
    (node     : I)
    (child    : Menu node → Form I)
    (previous : ∀ a, (child a).Unseen strategy (Info.seat node) past info)
  :
    (choice node child).Unseen strategy (Info.seat node) past info
  :=
    by
    intro seen other ⟨recalled, below⟩ apart
    have moved   : info ≠ node := fun same => apart (by simp [same, recalled])
    have shorter : ∀ a, ¬ (⟨node, a⟩ :: seen (Info.seat node)) <:+ past info :=
      fun _ longer => apart ((List.suffix_cons _ _).trans longer)
    rw [mass_myturn strategy other info child moved]
    exact Finset.sum_eq_zero fun a _ => previous a _ other (below a) (by simpa [recalled] using shorter a)

theorem
  unseen_urturn
    {strategy : Strategy I}
    {seat     : Fin 2}
    {past     : I → List (Choice I)}
    {info     : I}
    (node     : I)
    (child    : Menu node → Form I)
    (distinct : Info.seat node ≠ seat)
    (previous : ∀ a, (child a).Unseen strategy seat past info)
  :
    (choice node child).Unseen strategy seat past info
  :=
    by
    intro seen other ⟨_, below⟩ apart
    have kept := fun a => (Function.update_of_ne (Ne.symm distinct) (⟨node, a⟩ :: past node) seen).symm
    rw [mass_urturn strategy other info child distinct]
    exact Finset.sum_eq_zero fun a _ => previous a _ _ (below a) (kept a ▸ apart)

/-- Below a node, an infoset whose past does not extend what its seat has seen is never reached. -/
theorem
  unseen
    (strategy : Strategy I)
    (seat     : Fin 2)
    (past     : I → List (Choice I))
    (info     : I)
    (game     : Form I)
  :
    game.Unseen strategy seat past info
  :=
    seat_induction
      (fun _ _ _ _ _ => rfl)
      unseen_chance
      unseen_myturn
      unseen_urturn
      seat
      game

/-- Below `game`, `info`'s nodes are reached at most as often as `game` is. -/
def
  Capped
    (strategy : Strategy I)
    (seat     : Fin 2)
    (past     : I → List (Choice I))
    (info     : I)
    (game     : Form I)
  :
    Prop
  :=
    ∀ seen other,
    0 ≤ other →
    game.Recalls past seen →
    game.mass strategy seat other info ≤ other

theorem
  capped_chance
    {strategy : Strategy I}
    {seat     : Fin 2}
    {past     : I → List (Choice I)}
    {info     : I}
    (odds     : Simplex E)
    (child    : E → Form I)
    (previous : ∀ e, (child e).Capped strategy seat past info)
  :
    (chance odds child).Capped strategy seat past info
  :=
    by
    intro seen other semipos below
    rw [mass_chance]
    exact sum_le_weighted odds _ other fun e => previous e seen _ (mul_nonneg semipos (odds.density_nonneg e)) (below e)

/-- At its own infoset, recall leaves nothing below to reach it again. -/
theorem
  capped_self
    {strategy : Strategy I}
    {past     : I → List (Choice I)}
    (node     : I)
    (child    : Menu node → Form I)
  :
    (choice node child).Capped strategy (Info.seat node) past node
  :=
    by
    intro seen other _ ⟨recalled, below⟩
    have empty : ∀ a, (child a).mass strategy (Info.seat node) other node = 0 := by
      intro a
      refine unseen strategy _ past node (child a) _ other (below a) ?_
      rw [
          Function.update_self,
        ← recalled
      ]
      exact fun longer => by simpa [recalled] using longer.length_le
    simp [
      mass_self,
      empty
    ]

theorem
  capped_myturn
    {strategy : Strategy I}
    {past     : I → List (Choice I)}
    {info     : I}
    (node     : I)
    (child    : Menu node → Form I)
    (moved    : info ≠ node)
    (previous : ∀ a, (child a).Capped strategy (Info.seat node) past info)
  :
    (choice node child).Capped strategy (Info.seat node) past info
  :=
    by
    intro seen other semipos ⟨_, below⟩
    have dead := fun a apart => unseen strategy _ past info (child a) _ other (below a)
      (by
        rw [Function.update_self]
        exact apart)
    rw [mass_myturn strategy other info child moved]
    exact sum_le_of_unique _ _ other (fun _ _ => Choice.eq_of_suffix) (fun a => previous a _ other semipos (below a))
      dead semipos

theorem
  capped_urturn
    {strategy : Strategy I}
    {seat     : Fin 2}
    {past     : I → List (Choice I)}
    {info     : I}
    (node     : I)
    (child    : Menu node → Form I)
    (distinct : Info.seat node ≠ seat)
    (previous : ∀ a, (child a).Capped strategy seat past info)
  :
    (choice node child).Capped strategy seat past info
  :=
    by
    intro seen other semipos ⟨_, below⟩
    rw [mass_urturn strategy other info child distinct]
    exact sum_le_weighted (strategy node) _ other fun a =>
      previous a _ _ (mul_nonneg semipos ((strategy node).density_nonneg a)) (below a)

theorem
  capped_mine
    {strategy : Strategy I}
    {past     : I → List (Choice I)}
    {info     : I}
    (node     : I)
    (child    : Menu node → Form I)
    (previous : ∀ a, (child a).Capped strategy (Info.seat node) past info)
  :
    (choice node child).Capped strategy (Info.seat node) past info
  :=
    by
    by_cases same : info = node
    · obtain rfl := same
      exact capped_self info child
    · exact capped_myturn node child same previous

/-- Perfect recall: an infoset's nodes below any node are reached at most as often as that node. -/
theorem
  capped
    (strategy : Strategy I)
    (seat     : Fin 2)
    (past     : I → List (Choice I))
    (info     : I)
    (game     : Form I)
  :
    game.Capped strategy seat past info
  :=
    seat_induction
      (fun _ _ _ semipos _ => semipos)
      capped_chance
      capped_mine
      capped_urturn
      seat
      game

end Form
