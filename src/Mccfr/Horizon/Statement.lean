import Mccfr.Horizon.Converge
import Mccfr.Horizon.Nash

namespace Horizon

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  {S : Type*}
  {H : Type*}
  {D : ℕ}
  [Info I E P]
  [DecidableEq H]
  [NeZero D]

/-- **Headline.** MCCFR solves a depth-limited game: its average strategy has expected exploitability `O(1 / √epochs)`.

[Brown et al. 2018]. The whole game, two-player and zero-sum with perfect recall and rewards within `bound`, is cut at
a horizon where every player picks one of `D` continuations in secret, and is paid what the rest is worth under the
picks. Whatever the continuations, the bound is `mccfr_external_exploit_in_expectation`'s, over the infosets above the
horizon and each player's labels at it. -/
theorem
  depth_limited_exploit_in_expectation
    {bound         : ℝ}
    [Fintype I]
    [Fintype H]
    [DecidableEq E]
    (horizon       : Horizon I S H)
    (heads         : HeadsUp P)
    (zerosum       : horizon.whole.game.Zerosum)
    (bounded       : horizon.whole.game.Bounded bound)
    (continuations : Fin D → Strategy I)
    (epochs        : ℕ)
    [NeZero epochs]
  :
    let ε              := Extensive.summedRate (Depth I H D) bound epochs / epochs
    let runs           := (horizon.limited continuations).mccfrExternal epochs
    let exploitability := fun memory => (horizon.limited continuations).exploit memory.averageStrategy
    runs.mean exploitability ≤ ε
  :=
    horizon.mean_exploit_limited_le heads zerosum bounded continuations epochs

/-- **Headline.** The depth-limited game means what it says: under sure picks it is worth what the whole game is.

[Brown et al. 2018]. If no player forgets its label past the horizon, a strategy whose picks follow `plan` is worth, to
every player, what the whole game is worth when each plays the strategy above the horizon and, past it, the continuation
it picked at its label. -/
theorem
  depth_limited_value
    {origin        : I → Option H}
    [Finite H]
    (horizon       : Horizon I S H)
    (placed        : horizon.Placed origin)
    (continuations : Fin D → Strategy I)
    (strategy      : Strategy (Depth I H D))
    (plan          : P × H → Fin D)
    (sure          : ∀ seat, Depth.picked strategy seat = Simplex.pure (plan seat))
    (player        : P)
  :
    let limited := (horizon.limited continuations).game
    let resumed := (Depth.played strategy).resume continuations origin plan
    limited.value strategy player = horizon.whole.game.value resumed player
  :=
    horizon.value_limited_of_pure placed continuations strategy plan sure player

/-- **Headline.** An equilibrium survives the cut: if it is one of the continuations, it solves the depth-limited game.

[Brown et al. 2018]. A strategy `ε`-Nash in the whole game and one of the continuations is `ε`-Nash in the
depth-limited game when it is played above the horizon and picked at it, whatever the other continuations are, for any
number of players. The converse is not claimed: a solution of the depth-limited game is only as good as its
continuations. -/
theorem
  depth_limited_nash
    {origin        : I → Option H}
    {continuations : Fin D → Strategy I}
    {index         : Fin D}
    {ε             : ℝ}
    [Finite H]
    (horizon       : Horizon I S H)
    (placed        : horizon.Placed origin)
    (nash          : horizon.whole.IsNash ε (continuations index))
  :
    (horizon.limited continuations).IsNash ε (Depth.follow (continuations index) index)
  :=
    horizon.isNash_limited placed nash

end Horizon
