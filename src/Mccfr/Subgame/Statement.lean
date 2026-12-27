import Mccfr.Subgame.Converge
import Mccfr.Subgame.Nash

namespace Subgame

variable
  {I        : Type*}
  {E        : Type*}
  {P        : Type*}
  {S        : Type*}
  [Info I E P]
  [Fintype S]
  [DecidableEq S]
  {strategy : Strategy I}

/-- **Headline.** The whole game's value splits at a subgame dealt by reach.

[Brown & Sandholm 2017b]. Play `solved` in the subgame and `strategy` above it: the whole game is worth, to every
player, what the part missing the subgame is, plus how often the strategy enters the subgame times what the subgame is
worth when chance deals its states in proportion to how often the strategy enters at each. -/
theorem
  subgame_value
    (subgame  : Subgame I S)
    (positive : 0 < subgame.trunk.arrival strategy)
    (solved   : Strategy (Deal I S))
    (player   : P)
  :
    let resolved := (Deal.played solved).resolve strategy subgame.inside
    subgame.whole.game.value resolved player =
    subgame.missed strategy player +
    subgame.reach strategy * (subgame.dealt strategy positive).game.value solved player
  :=
    subgame.value_resolve positive solved player

/-- **Headline.** An equilibrium is one in every subgame it enters, dealt by its own reach.

[Brown & Sandholm 2017b]. `ε`-Nash in the whole game is `ε` over the subgame's reach Nash in the subgame. The converse
fails, which is why solving a subgame by itself is called unsafe: it holds the others' ranges fixed. -/
theorem
  subgame_nash
    {ε        : ℝ}
    (subgame  : Subgame I S)
    (positive : 0 < subgame.trunk.arrival strategy)
    (nash     : subgame.whole.IsNash ε strategy)
  :
    (subgame.dealt strategy positive).IsNash (ε / subgame.reach strategy) (Deal.replay strategy)
  :=
    subgame.isNash_dealt positive nash

/-- **Headline.** MCCFR solves a subgame dealt by reach, whatever strategy it is entered under.

[Brown & Sandholm 2017b]. For two players, if every state's game is zero-sum with rewards within `bound`, the average
strategy's expected exploitability in the subgame is at most `mccfr_external_exploit_in_expectation`'s bound. -/
theorem
  subgame_exploit_in_expectation
    {bound    : ℝ}
    [Fintype I]
    [DecidableEq E]
    (subgame  : Subgame I S)
    (positive : 0 < subgame.trunk.arrival strategy)
    (heads    : HeadsUp P)
    (zerosum  : ∀ state, (subgame.rest state).Zerosum)
    (bounded  : ∀ state, (subgame.rest state).Bounded bound)
    (epochs   : ℕ)
    [NeZero epochs]
  :
    let ε              := Extensive.summedRate (Deal I S) bound epochs / epochs
    let runs           := (subgame.dealt strategy positive).mccfrExternal epochs
    let exploitability := fun memory => (subgame.dealt strategy positive).exploit memory.averageStrategy
    runs.mean exploitability ≤ ε
  :=
    subgame.mean_exploit_dealt_le positive heads zerosum bounded epochs

end Subgame
