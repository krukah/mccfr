import Mccfr.Choice.Below
import Mccfr.Game.Induction
import Mccfr.Game.Recall
import Mccfr.Strategy
namespace Game

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Info I E P]
  {M : I → Type*}
  [∀ info, AddCommMonoid (M info)]

/-- At `player`'s infosets: a `payload` of each of its nodes, weighted by the others' reach and summed over the
nodes. Counterfactual values and mass are both this fold. -/
noncomputable def
  gather
    (payload  : ∀ info, (Menu info → Game I) → ℝ → M info)
    (strategy : Strategy I)
    (player   : P)
    (reach    : ℝ)
    (game     : Game I)
  :
    ∀ info, M info
  :=
    match game with
    | leaf _ =>
      0
    | roll odds child =>
      ∑ e, (child e).gather payload strategy player (reach * odds.density e)
    | move info child =>
      if Info.player info = player
      then
        Pi.single info (payload info child reach) +
        ∑ a, (child a).gather payload strategy player reach
      else
        ∑ a, (child a).gather payload strategy player (reach * (strategy info).density a)

variable
  (payload  : ∀ info, (Menu info → Game I) → ℝ → M info)
  (strategy : Strategy I)
  (reach    : ℝ)
  (info     : I)

/-- At a chance node, the fold passes to the children, scaled by the odds. -/
theorem
  gather_roll
    (player : P)
    (odds   : Simplex E)
    (child  : E → Game I)
  :
    (roll odds child).gather payload strategy player reach info =
    ∑ e, (child e).gather payload strategy player (reach * odds.density e) info
  :=
    by
    simp [gather]

/-- At its own node, the fold is the node's payload, plus what lies below. -/
theorem
  gather_self
    (child : Menu info → Game I)
  :
    (move info child).gather payload strategy (Info.player info) reach info =
    payload info child reach + ∑ a, (child a).gather payload strategy (Info.player info) reach info
  :=
    by
    simp [gather]

/-- At a node the player owns, another infoset's fold is its children's. -/
theorem
  gather_mine
    {node  : I}
    (child : Menu node → Game I)
    (moved : info ≠ node)
  :
    (move node child).gather payload strategy (Info.player node) reach info =
    ∑ a, (child a).gather payload strategy (Info.player node) reach info
  :=
    by
    simp [
      gather,
      Pi.single_eq_of_ne moved
    ]

/-- At a node the player does not own, the fold passes to the children, scaled by the strategy. -/
theorem
  gather_them
    {player   : P}
    {node     : I}
    (child    : Menu node → Game I)
    (distinct : Info.player node ≠ player)
  :
    (move node child).gather payload strategy player reach info =
    ∑ a, (child a).gather payload strategy player (reach * (strategy node).density a) info
  :=
    by
    simp [
      gather,
      distinct
    ]

/-- Below `game`, the fold is empty at `info` once its past stops extending what its player has seen. -/
def
  Unreached
    (player : P)
    (past   : Past I)
    (game   : Game I)
  :
    Prop
  :=
    ∀ seen reach,
    game.Recalls past seen →
    ¬ seen player <:+ past info →
    game.gather payload strategy player reach info = 0

/-- Below a node, the fold is empty at an infoset whose past does not extend what its player has seen. -/
theorem
  unreached
    (player : P)
    (past   : Past I)
    (game   : Game I)
  :
    game.Unreached payload strategy info player past
  :=
    player_induction
      (fun _ _ _ _ _ => rfl)
      (fun _ _ previous seen _ below apart =>
        (gather_roll _ _ _ _ _ _ _).trans (Finset.sum_eq_zero fun e _ => previous e seen _ (below e) apart))
      (fun node child previous seen reach ⟨recalled, below⟩ apart => by
        have moved   : info ≠ node := fun same => apart (by simp [same, recalled])
        have shorter : ∀ a, ¬ (⟨node, a⟩ :: seen (Info.player node)) <:+ past info :=
          fun _ longer => apart ((List.suffix_cons _ _).trans longer)
        rw [gather_mine payload strategy reach info child moved]
        exact Finset.sum_eq_zero fun a _ => previous a _ reach (below a) (by simpa [recalled] using shorter a))
      (fun node child distinct previous seen reach recalled apart => by
        rw [gather_them payload strategy reach info child distinct]
        exact Finset.sum_eq_zero fun a _ => previous a _ _ (recalled.2 a)
          ((Function.update_of_ne (Ne.symm distinct) (⟨node, a⟩ :: past node) seen).symm ▸ apart))
      player
      game

end Game
