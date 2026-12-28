import Mccfr.Extensive.Exploit
import Mccfr.Sprout.Value
import Mccfr.Nest.Drop
import Mccfr.Nesting
namespace Nesting

variable
  [Info I E P]
  {J         : Type*}
  {O         : Type*}
  [DecidableEq J]
  [Fintype O]
  {told      : J → I}
  {offer     : J → Finset O}
  {strategy  : Strategy (Nest told offer)}
  {blueprint : Strategy I}

/-- Against a strategy that plays as the blueprint does until an off-tree action, a deviation in the blueprint's game
gains what it gains in the nested one. -/
theorem
  deviationGain_original
    (nesting    : Nesting told offer)
    (follows    : nesting.tree.Follows strategy blueprint)
    (comparator : Strategy I)
    (player     : P)
  :
    nesting.original.deviationGain comparator player blueprint =
    nesting.augmented.deviationGain (Nest.pull comparator) player strategy
  :=
    (congrArg₂ HSub.hSub
      (nesting.tree.value_game player (follows.splice comparator player))
      (nesting.tree.value_game player follows)).symm

/-- A strategy Nash up to `epsilon` in the nested game, which plays as a blueprint does until an off-tree action, makes
the blueprint Nash up to `epsilon` in the game it was trained on. -/
theorem
  isNash_original
    (nesting : Nesting told offer)
    (follows : nesting.tree.Follows strategy blueprint)
    {epsilon : ℝ}
    (nash    : nesting.augmented.IsNash epsilon strategy)
  :
    nesting.original.IsNash epsilon blueprint
  :=
    fun comparators =>
      (Finset.sum_le_sum fun player _ => (nesting.deviationGain_original follows (comparators player) player).le).trans
        (nash fun player => Nest.pull (comparators player))

/-- Reading off-tree actions as their stand-ins, action translation [Brown & Sandholm 2017b], never helps: a blueprint
is at least as exploitable in the nested game as in the game it was trained on. -/
theorem
  exploit_original_le
    (nesting   : Nesting told offer)
    {bound     : ℝ}
    (bounded   : nesting.augmented.game.Bounded bound)
    (blueprint : Strategy I)
  :
    nesting.original.exploit blueprint ≤ nesting.augmented.exploit (Nest.pull blueprint)
  :=
    Extensive.exploit_le_of_isNash
      (nesting.isNash_original (nesting.tree.follows_pull blueprint) (nesting.augmented.isNash_exploit bounded _))

/-- A strategy that never takes an off-tree action [Brown & Sandholm 2017b] is a strategy of the blueprint's game: worth
the same to every player there, and Nash up to `epsilon` if it is in the nested game. -/
theorem
  exists_original
    (nesting  : Nesting told offer)
    {near     : Set (Nest told offer)}
    (nodes    : nesting.tree.Nodes fun info => info ∈ near)
    (faithful : Set.InjOn told near)
    (strategy : Strategy (Nest told offer))
    (never    : ∀ info ∈ near, ∀ extra, (strategy info).density (Nest.split (Sum.inr extra)) = 0)
  :
    ∃ blueprint : Strategy I,
    (∀ player, nesting.augmented.game.value strategy player = nesting.original.game.value blueprint player) ∧
    ∀ epsilon, nesting.augmented.IsNash epsilon strategy → nesting.original.IsNash epsilon blueprint
  :=
    by
    obtain ⟨blueprint, plays⟩ := Nest.exists_pull faithful strategy never
    have follows : nesting.tree.Follows strategy blueprint := nodes.mono plays
    exact ⟨blueprint, fun player => nesting.tree.value_game player follows, fun _ => nesting.isNash_original follows⟩

end Nesting
