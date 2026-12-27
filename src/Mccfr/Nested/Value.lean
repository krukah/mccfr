import Mccfr.Game.Value.Mean
import Mccfr.Nest.Strategy
import Mccfr.Nested
namespace Nested

variable
  [Info I E P]
  {J     : Type*}
  {O     : Type*}
  {told  : J → I}
  {offer : J → Finset O}
  [DecidableEq J]
  [Fintype O]

/-- Before any off-tree action, `strategy` plays as the blueprint does, so it never takes one. -/
abbrev
  Follows
    (strategy  : Strategy (Nest told offer))
    (blueprint : Strategy I)
    (nested    : Nested told offer)
  :
    Prop
  :=
    nested.Trunk fun info => strategy info = Nest.pull blueprint info

/-- A strategy that plays as the blueprint does until an off-tree action is worth what the blueprint is worth in the
game it was trained on, whatever it plays after one. -/
theorem
  value_game
    {strategy  : Strategy (Nest told offer)}
    {blueprint : Strategy I}
    (player    : P)
    (nested    : Nested told offer)
    (follows   : nested.Follows strategy blueprint)
  :
    nested.game.value strategy player = nested.trim.value blueprint player
  :=
    by
    induction nested with
    | leaf _ =>
      rfl
    | roll odds child previous =>
      rw [
        game,
        trim,
        Game.value_roll,
        Game.value_roll,
        Simplex.mean_map
      ]
      exact congrArg _ (funext fun e => previous e (follows e))
    | move info child extra previous =>
      rw [
        game,
        trim,
        Game.value_move,
        Game.value_move,
        follows.1,
        Nest.pull,
        Simplex.mean_map
      ]
      simp only [Nest.keep, Equiv.symm_apply_apply, Sum.elim_inl]
      exact congrArg _ (funext fun a => previous a (follows.2 a))

/-- The blueprint, read where the game has left it, plays as the blueprint does. -/
theorem
  follows_pull
    (blueprint : Strategy I)
    (nested    : Nested told offer)
  :
    nested.Follows (Nest.pull blueprint) blueprint
  :=
    by
    induction nested with
    | leaf _ =>
      exact trivial
    | roll _ _ previous =>
      exact previous
    | move _ _ _ previous =>
      exact ⟨rfl, previous⟩

/-- A deviation the blueprint's game allows is one the nested game allows, and is worth the same. -/
theorem
  Follows.splice
    {strategy   : Strategy (Nest told offer)}
    {blueprint  : Strategy I}
    {nested     : Nested told offer}
    (follows    : nested.Follows strategy blueprint)
    (comparator : Strategy I)
    (player     : P)
  :
    nested.Follows ((Nest.pull comparator).splice strategy player) (comparator.splice blueprint player)
  :=
    follows.mono fun info same => by
      rw [Nest.pull_splice]
      exact congrArg (ite _ _) same

end Nested
