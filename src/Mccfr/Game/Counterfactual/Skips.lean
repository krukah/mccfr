import Mccfr.Game.Counterfactual.Hidden
import Mccfr.Game.Pruned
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
  {former : Strategy I}
  {latter : Strategy I}
  {past   : Past I}
  {choice : Choice I}
  {info   : I}
  {edge   : Menu info}

/-- Below `game`, a node above `choice`, the edge at `info` is worth the same under both strategies. -/
def
  Skips
    (former : Strategy I)
    (latter : Strategy I)
    (past   : Past I)
    (choice : Choice I)
    (info   : I)
    (edge   : Menu info)
    (player : P)
    (game   : Game I)
  :
    Prop
  :=
    ∀ seen reach,
    game.Recalls past seen →
    (∀ mover, ¬ (choice :: past choice.1) <:+ seen mover) →
    game.counterfactual former player reach info edge =
    game.counterfactual latter player reach info edge

theorem
  skips_roll
    {player   : P}
    (odds     : Simplex E)
    (child    : E → Game I)
    (previous : ∀ e, (child e).Skips former latter past choice info edge player)
  :
    (roll odds child).Skips former latter past choice info edge player
  :=
    by
    intro seen reach below fresh
    rw [
      counterfactual_roll,
      counterfactual_roll
    ]
    exact Finset.sum_congr rfl fun e _ => previous e seen _ (below e) fresh

/-- At its own infoset, recall leaves nothing below to reach it again: the edge is worth its child. -/
theorem
  skips_self
    (prunes : former.Prunes past choice latter)
    (miss   : (⟨info, edge⟩ : Choice I) ≠ choice)
    (child  : Menu info → Game I)
  :
    (move info child).Skips former latter past choice info edge (Info.player info)
  :=
    by
    intro seen reach ⟨here, below⟩ fresh
    have empty : ∀ (strategy : Strategy I) a,
        (child a).counterfactual strategy (Info.player info) reach info = 0 := by
      intro strategy a
      refine hidden strategy _ past info (child a) _ reach (below a) ?_
      rw [Function.update_self]
      exact fun longer => by simpa using longer.length_le
    have worth := pruned prunes (Info.player info) (child edge) _ (below edge)
      (Choice.not_suffix_update fresh here fun same => miss (List.cons.inj same).1.symm)
    rw [
      counterfactual_self,
      counterfactual_self,
      worth
    ]
    simp only [
      empty,
      Pi.zero_apply
    ]

/-- At the player's own node, the child below `choice` holds no node of an infoset outside it. -/
theorem
  skips_mine
    (outside  : ¬ choice.Below past info)
    (node     : I)
    (child    : Menu node → Game I)
    (moved    : info ≠ node)
    (previous : ∀ a, (child a).Skips former latter past choice info edge (Info.player node))
  :
    (move node child).Skips former latter past choice info edge (Info.player node)
  :=
    by
    intro seen reach ⟨here, below⟩ fresh
    rw [
      counterfactual_mine former reach info edge child moved,
      counterfactual_mine latter reach info edge child moved
    ]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hit : (⟨node, a⟩ : Choice I) = choice
    · obtain rfl := hit
      have apart : ¬ Function.update seen (Info.player node) (⟨node, a⟩ :: past node) (Info.player node) <:+
          past info := by
        rw [Function.update_self]
        exact outside
      rw [
        hidden former _ past info (child a) _ reach (below a) apart,
        hidden latter _ past info (child a) _ reach (below a) apart
      ]
    · exact previous a _ reach (below a)
        (Choice.not_suffix_update fresh here fun same => hit (List.cons.inj same).1.symm)

/-- At another player's node, the child below `choice` is never reached. -/
theorem
  skips_them
    {player   : P}
    (prunes   : former.Prunes past choice latter)
    (node     : I)
    (child    : Menu node → Game I)
    (distinct : Info.player node ≠ player)
    (previous : ∀ a, (child a).Skips former latter past choice info edge player)
  :
    (move node child).Skips former latter past choice info edge player
  :=
    by
    intro seen reach ⟨here, below⟩ fresh
    have same := prunes.2 node fun longer => fresh (Info.player node) (here.symm ▸ longer)
    rw [
      counterfactual_them former reach info edge child distinct,
      counterfactual_them latter reach info edge child distinct,
      same
    ]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hit : (⟨node, a⟩ : Choice I) = choice
    · have zero : (latter node).density a = 0 := by
        obtain rfl := hit
        rw [← same]
        exact prunes.1
      rw [
        zero,
        mul_zero,
        counterfactual_zero,
        counterfactual_zero
      ]
    · exact previous a _ _ (below a)
        (Choice.not_suffix_update fresh here fun same => hit (List.cons.inj same).1.symm)

/-- Locality: outside `choice`'s subtree, every edge but `choice` is worth the same under two strategies that
differ only inside it, when neither takes `choice`. -/
theorem
  skips
    (prunes  : former.Prunes past choice latter)
    (outside : ¬ choice.Below past info)
    (miss    : (⟨info, edge⟩ : Choice I) ≠ choice)
    (player  : P)
    (game    : Game I)
  :
    game.Skips former latter past choice info edge player
  :=
    info_induction
      (motive := fun player game => game.Skips former latter past choice info edge player)
      (fun _ _ _ _ _ => rfl)
      skips_roll
      (fun child _ => skips_self prunes miss child)
      (skips_mine outside)
      (skips_them prunes)
      player
      game

end Game
