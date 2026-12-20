import Mccfr.Game.Counterfactual
import Mccfr.Game.ValueUnchanged
namespace Game

variable
  [Info I E P]
  {former : Strategy I}
  {latter : Strategy I}
  {past   : InfosetPast I}
  {choice : Choice I}
  {info   : I}
  {edge   : Menu info}

/-- Below `game`, a node above `choice`, the edge at `info` is worth the same under both strategies. -/
def
  CounterfactualUnchanged
    (former : Strategy I)
    (latter : Strategy I)
    (past   : InfosetPast I)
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

/-- At the player's own node, the child below `choice` holds no node of an infoset outside it. -/
theorem
  counterfactualUnchanged_mine
    (outside  : ¬ choice.Below past info)
    (node     : I)
    (child    : Menu node → Game I)
    (moved    : info ≠ node)
    (previous : ∀ a, (child a).CounterfactualUnchanged former latter past choice info edge (Info.player node))
  :
    (move node child).CounterfactualUnchanged former latter past choice info edge (Info.player node)
  :=
    by
    intro seen reach ⟨here, below⟩ fresh
    simp only [
      counterfactual,
      gather_mine moved,
      Finset.sum_apply
    ]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hit : (⟨node, a⟩ : Choice I) = choice
    · obtain rfl := hit
      have apart :
          ¬ Function.update seen (Info.player node) (⟨node, a⟩ :: past node) (Info.player node) <:+
            past info := by simpa using outside
      rw [
        unreached _ former info _ past (child a) _ reach (below a) apart,
        unreached _ latter info _ past (child a) _ reach (below a) apart
      ]
    · exact previous a _ reach (below a) (Choice.not_suffix_update fresh here hit)

/-- Locality: outside `choice`'s subtree, every edge but `choice` is worth the same under two strategies that
differ only inside it, when neither takes `choice`. -/
theorem
  counterfactualUnchanged
    (prunes  : former.Prunes past choice latter)
    (outside : ¬ choice.Below past info)
    (miss    : (⟨info, edge⟩ : Choice I) ≠ choice)
    (player  : P)
    (game    : Game I)
  :
    game.CounterfactualUnchanged former latter past choice info edge player
  :=
    info_induction
      (motive := fun player game => game.CounterfactualUnchanged former latter past choice info edge player)
      (leaf := fun _ _ _ _ _ => rfl)
      (roll := fun _ _ previous seen _ below fresh => by
        simp only [counterfactual, gather_roll, Finset.sum_apply]
        exact Finset.sum_congr rfl fun e _ => previous e seen _ (below e) fresh)
      (self := fun child _ _ reach ⟨here, below⟩ fresh => by
        have empty :
            ∀ (strategy : Strategy I) a, (child a).counterfactual strategy (Info.player info) reach info = 0 :=
          fun strategy a => unreached _ strategy info _ past (child a) _ reach (below a)
            (by simpa using Choice.not_below_self _ _)
        have worth := valueUnchanged prunes (Info.player info) (child edge) _ (below edge)
          (Choice.not_suffix_update fresh here miss)
        simp only [
          counterfactual,
          gather_self,
          Pi.add_apply,
          Finset.sum_apply,
          worth,
          empty,
          Pi.zero_apply
        ])
      (mine := counterfactualUnchanged_mine outside)
      (them := fun node _ distinct previous _ _ ⟨here, below⟩ fresh => by
        have same := prunes.2 node fun longer => fresh (Info.player node) (here.symm ▸ longer)
        simp only [counterfactual, gather_them distinct, Finset.sum_apply, ← same]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hit : (⟨node, a⟩ : Choice I) = choice
        · simp only [prunes.density_eq_zero hit, mul_zero, counterfactual_zero]
        · exact previous a _ _ (below a) (Choice.not_suffix_update fresh here hit))
      player
      game

end Game
