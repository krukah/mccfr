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
  {player : P}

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

theorem
  pruned_roll
    (odds     : Simplex E)
    (child    : E → Game I)
    (previous : ∀ e, (child e).Pruned former latter past choice player)
  :
    (roll odds child).Pruned former latter past choice player
  :=
    by
    intro seen below fresh
    simp only [value]
    exact Finset.sum_congr rfl fun e _ => congrArg _ (previous e seen (below e) fresh)

/-- The child below `choice` is never reached; the others are still above it. -/
theorem
  pruned_move
    (prunes   : former.Prunes past choice latter)
    (info     : I)
    (child    : Menu info → Game I)
    (previous : ∀ a, (child a).Pruned former latter past choice player)
  :
    (move info child).Pruned former latter past choice player
  :=
    by
    intro seen ⟨here, below⟩ fresh
    have same := prunes.2 info fun longer => fresh (Info.player info) (here.symm ▸ longer)
    simp only [value]
    rw [same]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hit : (⟨info, a⟩ : Choice I) = choice
    · have zero : (latter info).density a = 0 := by
        obtain rfl := hit
        rw [← same]
        exact prunes.1
      rw [
        zero,
        zero_mul,
        zero_mul
      ]
    · exact congrArg _ (previous a _ (below a)
        (Choice.not_suffix_update fresh here fun same => hit (List.cons.inj same).1.symm))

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
    by
    induction game with
    | leaf reward =>
      exact fun _ _ _ => rfl
    | roll odds child previous =>
      exact pruned_roll odds child previous
    | move info child previous =>
      exact pruned_move prunes info child previous

end Game
