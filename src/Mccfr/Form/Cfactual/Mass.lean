import Mccfr.Form.Induction
import Mccfr.Form.Recall
import Mccfr.Simplex.Density
import Mccfr.Choice.Suffix
import Mccfr.Strategy
namespace Form

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]
  [DecidableEq I]

/-- At `player`'s infosets: how often the others reach it, summed over its nodes. -/
noncomputable def
  mass
    (strategy : Strategy I)
    (player   : Player)
    (reach    : ℝ)
    (game     : Form I)
  :
    I → ℝ
  :=
    match game with
    | ending _ =>
      0
    | chance odds child =>
      ∑ e, (child e).mass strategy player (reach * odds.density e)
    | choice info child =>
      if Info.player info = player
      then
        Pi.single info reach +
        ∑ a, (child a).mass strategy player reach
      else
        ∑ a, (child a).mass strategy player (reach * (strategy info).density a)

/-- At a chance node, mass passes to the children, scaled by the odds. -/
theorem
  mass_chance
    (strategy : Strategy I)
    (player   : Player)
    (reach    : ℝ)
    (info     : I)
    (odds     : Simplex E)
    (child    : E → Form I)
  :
    (chance odds child).mass strategy player reach info =
    ∑ e, (child e).mass strategy player (reach * odds.density e) info
  :=
    by
    simp [mass]

/-- At its own node, mass is the others' reach, plus what lies below. -/
theorem
  mass_self
    (strategy : Strategy I)
    (reach    : ℝ)
    (node     : I)
    (child    : Menu node → Form I)
  :
    (choice node child).mass strategy (Info.player node) reach node =
    reach + ∑ a, (child a).mass strategy (Info.player node) reach node
  :=
    by
    simp [mass]

/-- At a node the player owns, another infoset's mass is its children's. -/
theorem
  mass_myturn
    (strategy : Strategy I)
    (reach    : ℝ)
    (info     : I)
    {node     : I}
    (child    : Menu node → Form I)
    (moved    : info ≠ node)
  :
    (choice node child).mass strategy (Info.player node) reach info =
    ∑ a, (child a).mass strategy (Info.player node) reach info
  :=
    by
    simp [
      mass,
      Pi.single_eq_of_ne moved
    ]

/-- At a node the player does not own, mass passes to the children, scaled by the strategy. -/
theorem
  mass_urturn
    (strategy : Strategy I)
    {player   : Player}
    (reach    : ℝ)
    (info     : I)
    {node     : I}
    (child    : Menu node → Form I)
    (distinct : Info.player node ≠ player)
  :
    (choice node child).mass strategy player reach info =
    ∑ a, (child a).mass strategy player (reach * (strategy node).density a) info
  :=
    by
    simp [
      mass,
      distinct
    ]

/-- Below `game`, `info` is never reached once its past stops extending what its player has seen. -/
def
  Unseen
    (strategy : Strategy I)
    (player   : Player)
    (past     : I → List (Choice I))
    (info     : I)
    (game     : Form I)
  :
    Prop
  :=
    ∀ seen reach,
    game.Recalls past seen →
    ¬ seen player <:+ past info →
    game.mass strategy player reach info = 0

theorem
  unseen_chance
    {strategy : Strategy I}
    {player   : Player}
    {past     : I → List (Choice I)}
    {info     : I}
    (odds     : Simplex E)
    (child    : E → Form I)
    (previous : ∀ e, (child e).Unseen strategy player past info)
  :
    (chance odds child).Unseen strategy player past info
  :=
    by
    intro seen reach below apart
    rw [mass_chance]
    exact Finset.sum_eq_zero fun e _ => previous e seen _ (below e) apart

theorem
  unseen_myturn
    {strategy : Strategy I}
    {past     : I → List (Choice I)}
    {info     : I}
    (node     : I)
    (child    : Menu node → Form I)
    (previous : ∀ a, (child a).Unseen strategy (Info.player node) past info)
  :
    (choice node child).Unseen strategy (Info.player node) past info
  :=
    by
    intro seen reach ⟨recalled, below⟩ apart
    have moved   : info ≠ node := fun same => apart (by simp [same, recalled])
    have shorter : ∀ a, ¬ (⟨node, a⟩ :: seen (Info.player node)) <:+ past info :=
      fun _ longer => apart ((List.suffix_cons _ _).trans longer)
    rw [mass_myturn strategy reach info child moved]
    exact Finset.sum_eq_zero fun a _ => previous a _ reach (below a) (by simpa [recalled] using shorter a)

theorem
  unseen_urturn
    {strategy : Strategy I}
    {player   : Player}
    {past     : I → List (Choice I)}
    {info     : I}
    (node     : I)
    (child    : Menu node → Form I)
    (distinct : Info.player node ≠ player)
    (previous : ∀ a, (child a).Unseen strategy player past info)
  :
    (choice node child).Unseen strategy player past info
  :=
    by
    intro seen reach ⟨_, below⟩ apart
    have kept := fun a => (Function.update_of_ne (Ne.symm distinct) (⟨node, a⟩ :: past node) seen).symm
    rw [mass_urturn strategy reach info child distinct]
    exact Finset.sum_eq_zero fun a _ => previous a _ _ (below a) (kept a ▸ apart)

/-- Below a node, an infoset whose past does not extend what its player has seen is never reached. -/
theorem
  unseen
    (strategy : Strategy I)
    (player   : Player)
    (past     : I → List (Choice I))
    (info     : I)
    (game     : Form I)
  :
    game.Unseen strategy player past info
  :=
    player_induction
      (fun _ _ _ _ _ => rfl)
      unseen_chance
      unseen_myturn
      unseen_urturn
      player
      game

/-- Below `game`, `info`'s nodes are reached at most as often as `game` is. -/
def
  Capped
    (strategy : Strategy I)
    (player   : Player)
    (past     : I → List (Choice I))
    (info     : I)
    (game     : Form I)
  :
    Prop
  :=
    ∀ seen reach,
    0 ≤ reach →
    game.Recalls past seen →
    game.mass strategy player reach info ≤ reach

theorem
  capped_chance
    {strategy : Strategy I}
    {player   : Player}
    {past     : I → List (Choice I)}
    {info     : I}
    (odds     : Simplex E)
    (child    : E → Form I)
    (previous : ∀ e, (child e).Capped strategy player past info)
  :
    (chance odds child).Capped strategy player past info
  :=
    by
    intro seen reach semipos below
    rw [mass_chance]
    exact odds.sum_le_of_forall_le_mul_density _ reach fun e =>
      previous e seen _ (mul_nonneg semipos (odds.density_nonneg e)) (below e)

/-- At its own infoset, recall leaves nothing below to reach it again. -/
theorem
  capped_self
    {strategy : Strategy I}
    {past     : I → List (Choice I)}
    (node     : I)
    (child    : Menu node → Form I)
  :
    (choice node child).Capped strategy (Info.player node) past node
  :=
    by
    intro seen reach _ ⟨recalled, below⟩
    have empty : ∀ a, (child a).mass strategy (Info.player node) reach node = 0 := by
      intro a
      refine unseen strategy _ past node (child a) _ reach (below a) ?_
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
    (previous : ∀ a, (child a).Capped strategy (Info.player node) past info)
  :
    (choice node child).Capped strategy (Info.player node) past info
  :=
    by
    intro seen reach semipos ⟨_, below⟩
    have dead := fun a apart => unseen strategy _ past info (child a) _ reach (below a)
      (by
        rw [Function.update_self]
        exact apart)
    rw [mass_myturn strategy reach info child moved]
    exact Weights.sum_le_of_unique _ _ reach
      (fun _ _ => Choice.eq_of_suffix)
      (fun a => previous a _ reach semipos (below a))
      dead
      semipos

theorem
  capped_urturn
    {strategy : Strategy I}
    {player   : Player}
    {past     : I → List (Choice I)}
    {info     : I}
    (node     : I)
    (child    : Menu node → Form I)
    (distinct : Info.player node ≠ player)
    (previous : ∀ a, (child a).Capped strategy player past info)
  :
    (choice node child).Capped strategy player past info
  :=
    by
    intro seen reach semipos ⟨_, below⟩
    rw [mass_urturn strategy reach info child distinct]
    exact (strategy node).sum_le_of_forall_le_mul_density _ reach fun a =>
      previous a _ _ (mul_nonneg semipos ((strategy node).density_nonneg a)) (below a)

/-- Perfect recall: an infoset's nodes below any node are reached at most as often as that node. -/
theorem
  capped
    (strategy : Strategy I)
    (player   : Player)
    (past     : I → List (Choice I))
    (info     : I)
    (game     : Form I)
  :
    game.Capped strategy player past info
  :=
    info_induction
      (fun _ _ _ semipos _ => semipos)
      capped_chance
      (fun child _ => capped_self info child)
      capped_myturn
      capped_urturn
      player
      game

end Form
