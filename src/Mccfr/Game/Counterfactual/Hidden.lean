import Mccfr.Game.Counterfactual
import Mccfr.Game.Recall
namespace Game

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [DecidableEq I]

/-- Below `game`, `info`'s counterfactual values stay empty once its past stops extending what its player has
seen. -/
def
  Hidden
    (strategy : Strategy I)
    (player   : P)
    (past     : Past I)
    (info     : I)
    (game     : Game I)
  :
    Prop
  :=
    ∀ seen reach,
    game.Recalls past seen →
    ¬ seen player <:+ past info →
    game.counterfactual strategy player reach info = 0

theorem
  hidden_roll
    {strategy : Strategy I}
    {player   : P}
    {past     : Past I}
    {info     : I}
    (odds     : Simplex E)
    (child    : E → Game I)
    (previous : ∀ e, (child e).Hidden strategy player past info)
  :
    (roll odds child).Hidden strategy player past info
  :=
    by
    intro seen reach below apart
    funext edge
    rw [counterfactual_roll]
    exact Finset.sum_eq_zero fun e _ => congrFun (previous e seen _ (below e) apart) edge

theorem
  hidden_mine
    {strategy : Strategy I}
    {past     : Past I}
    {info     : I}
    (node     : I)
    (child    : Menu node → Game I)
    (previous : ∀ a, (child a).Hidden strategy (Info.player node) past info)
  :
    (move node child).Hidden strategy (Info.player node) past info
  :=
    by
    intro seen reach ⟨recalled, below⟩ apart
    have moved   : info ≠ node := fun same => apart (by simp [same, recalled])
    have shorter : ∀ a, ¬ (⟨node, a⟩ :: seen (Info.player node)) <:+ past info :=
      fun _ longer => apart ((List.suffix_cons _ _).trans longer)
    funext edge
    rw [counterfactual_mine strategy reach info edge child moved]
    exact Finset.sum_eq_zero fun a _ =>
      congrFun (previous a _ reach (below a) (by simpa [recalled] using shorter a)) edge

theorem
  hidden_them
    {strategy : Strategy I}
    {player   : P}
    {past     : Past I}
    {info     : I}
    (node     : I)
    (child    : Menu node → Game I)
    (distinct : Info.player node ≠ player)
    (previous : ∀ a, (child a).Hidden strategy player past info)
  :
    (move node child).Hidden strategy player past info
  :=
    by
    intro seen reach ⟨_, below⟩ apart
    have kept := fun a => (Function.update_of_ne (Ne.symm distinct) (⟨node, a⟩ :: past node) seen).symm
    funext edge
    rw [counterfactual_them strategy reach info edge child distinct]
    exact Finset.sum_eq_zero fun a _ => congrFun (previous a _ _ (below a) (kept a ▸ apart)) edge

/-- Below a node, an infoset whose past does not extend what its player has seen has no counterfactual values. -/
theorem
  hidden
    (strategy : Strategy I)
    (player   : P)
    (past     : Past I)
    (info     : I)
    (game     : Game I)
  :
    game.Hidden strategy player past info
  :=
    player_induction
      (fun _ _ _ _ _ => rfl)
      hidden_roll
      hidden_mine
      hidden_them
      player
      game

/-- A node the others never reach has no counterfactual values. -/
theorem
  counterfactual_zero
    (strategy : Strategy I)
    (player   : P)
    (game     : Game I)
  :
    game.counterfactual strategy player 0 = 0
  :=
    by
    have scaled := game.scales strategy 0 player 0
    rw [
      mul_zero,
      zero_smul
    ] at scaled
    exact scaled

end Game
