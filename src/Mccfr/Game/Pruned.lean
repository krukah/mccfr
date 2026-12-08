import Mccfr.Game.Recall
import Mccfr.Game.Value
import Mccfr.Strategy.Prunes
namespace Game

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

variable
  {former : Strategy I}
  {latter : Strategy I}
  {past   : Past I}
  {choice : Choice I}

/-- Below `game`, a node above `choice`, `player` is paid the same under both strategies. -/
def
  Pruned
    (former : Strategy I)
    (latter : Strategy I)
    (past   : Past I)
    (choice : Choice I)
    (player : P)
    (game   : Game I)
  :
    Prop
  :=
    ∀ seen,
    game.Recalls past seen →
    (∀ mover, ¬ (choice :: past choice.1) <:+ seen mover) →
    game.value former player = game.value latter player

/-- A node above `choice` is worth the same under two strategies that differ only below it, an edge neither
takes. -/
theorem
  pruned
    (prunes : former.Prunes past choice latter)
    (player : P)
    (game   : Game I)
  :
    game.Pruned former latter past choice player
  :=
    Game.rec
      (fun _ _ _ _ => rfl)
      (fun _ _ previous seen below fresh =>
        Finset.sum_congr rfl fun e _ => congrArg _ (previous e seen (below e) fresh))
      (fun info _ previous seen ⟨here, below⟩ fresh => by
        have same := prunes.2 info fun longer => fresh (Info.player info) (here.symm ▸ longer)
        simp only [value]
        rw [← same]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hit : (⟨info, a⟩ : Choice I) = choice
        · rw [prunes.density_eq_zero hit, zero_mul, zero_mul]
        · exact congrArg _ (previous a _ (below a) (Choice.not_suffix_update fresh here hit)))
      game

end Game
