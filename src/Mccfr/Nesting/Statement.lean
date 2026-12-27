import Mccfr.Nesting.Converge
import Mccfr.Nesting.Nash

namespace Nesting

variable
  {I     : Type*}
  {J     : Type*}
  {E     : Type*}
  {O     : Type*}
  {P     : Type*}
  [Info I E P]
  [DecidableEq J]
  [Fintype O]
  {told  : J → I}
  {offer : J → Finset O}

/-- **Headline.** MCCFR solves a game whose menus gained the off-tree actions really taken.

[Brown & Sandholm 2017b], nested subgame solving. If the blueprint's game and the games past the off-tree actions are
zero-sum with rewards within `bound`, for two players, the average strategy of the nested game has expected
exploitability in it at most `mccfr_external_exploit_in_expectation`'s bound. -/
theorem
  nested_exploit_in_expectation
    {bound   : ℝ}
    [Fintype J]
    [DecidableEq E]
    [DecidableEq O]
    (nesting : Nesting told offer)
    (heads   : HeadsUp P)
    (zerosum : nesting.original.game.Zerosum)
    (even    : nesting.tree.Strays fun reward => ∑ player, reward player = 0)
    (bounded : nesting.original.game.Bounded bound)
    (within  : nesting.tree.Strays fun reward => ∀ player, |reward player| ≤ bound)
    (epochs  : ℕ)
    [NeZero epochs]
  :
    let ε              := Extensive.summedRate (Nest told offer) bound epochs / epochs
    let runs           := nesting.augmented.mccfrExternal epochs
    let exploitability := fun memory => nesting.augmented.exploit memory.averageStrategy
    runs.mean exploitability ≤ ε
  :=
    nesting.mean_exploit_augmented_le heads zerosum even bounded within epochs

/-- **Headline.** Offering an action nobody takes changes nothing: such a strategy is one of the blueprint's game.

[Brown & Sandholm 2017b]. If no two infosets before an off-tree action are told the same, a strategy that takes none
there reads as a strategy of the blueprint's game, worth the same to every player, and `ε`-Nash there if it is in the
nested game. -/
theorem
  nested_never_taken
    {near     : Set (Nest told offer)}
    (nesting  : Nesting told offer)
    (nodes    : nesting.tree.Nodes fun info => info ∈ near)
    (faithful : Set.InjOn told near)
    (strategy : Strategy (Nest told offer))
    (never    : ∀ info ∈ near, ∀ extra, (strategy info).density (Nest.split (Sum.inr extra)) = 0)
  :
    ∃ blueprint : Strategy I,
    (∀ player, nesting.augmented.game.value strategy player = nesting.original.game.value blueprint player) ∧
    ∀ ε, nesting.augmented.IsNash ε strategy → nesting.original.IsNash ε blueprint
  :=
    nesting.exists_original nodes faithful strategy never

/-- **Headline.** Reading an off-tree action as its stand-in never makes a blueprint safer.

[Brown & Sandholm 2017b], on action translation. `Nest.pull blueprint` plays at every infoset what the blueprint plays
at the one it is told of; it is at least as exploitable where off-tree actions may be taken as the blueprint is in the
game it was trained on. -/
theorem
  nested_translation_exploit
    {bound     : ℝ}
    (nesting   : Nesting told offer)
    (bounded   : nesting.augmented.game.Bounded bound)
    (blueprint : Strategy I)
  :
    nesting.original.exploit blueprint ≤ nesting.augmented.exploit (Nest.pull blueprint)
  :=
    nesting.exploit_original_le bounded blueprint

end Nesting
