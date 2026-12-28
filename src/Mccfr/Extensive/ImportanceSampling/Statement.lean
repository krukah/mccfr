import Mccfr.Extensive.ImportanceSampling.Converge

namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Info I E P]
  [Fintype I]
  [DecidableEq E]

/-- **Headline.** MCCFR may draw the other player's edges by any proposal, if it corrects them: it converges like
external sampling, `1 / floor` times slower.

[Lanctot et al. 2009] divide what they sample by its probability; here the walker still explores its own edges, and what
lies below another player's edge is scaled by the strategy's probability of it over the proposal's. The proposal must be
able to take every edge the strategy can, and to make any choices of a player's at least `floor` times as often. -/
theorem
  mccfr_importance_exploit_in_expectation
    {bound     : ℝ}
    {propose   : Strategy I → Strategy I}
    {floor     : ℝ}
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (positive  : 0 < floor)
    (unit      : floor ≤ 1)
    (covers    : ∀ strategy info a, (strategy info).density a ≠ 0 → (propose strategy info).density a ≠ 0)
    (explores  : ∀ strategy info a,
      floor * strategy.reach (⟨info, a⟩ :: extensive.past info) ≤
      (propose strategy).reach (⟨info, a⟩ :: extensive.past info))
    (epochs    : ℕ)
    [NeZero epochs]
  :
    let ε              := Extensive.summedRate I bound epochs / epochs / floor
    let runs           := extensive.mccfr (extensive.importanceSampling propose) epochs
    let exploitability := fun memory => extensive.exploit memory.averageStrategy
    runs.mean exploitability ≤ ε
  :=
    extensive.mean_exploit_importanceSampling_le heads zerosum bounded positive unit covers explores epochs

/-- **Headline.** Following the line really played at least half the time costs at most a factor `2 ^ (depth + 1)`.

[Lanctot et al. 2009]. Where `line` names an edge, a fair coin decides between it and a draw by the strategy; players
choose at most `depth` times before any infoset. -/
theorem
  mccfr_favor_exploit_in_expectation
    {bound     : ℝ}
    {depth     : ℕ}
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (shallow   : ∀ info, (extensive.past info).length ≤ depth)
    (line      : ∀ info : I, Option (Menu info))
    (epochs    : ℕ)
    [NeZero epochs]
  :
    let ε              := Extensive.summedRate I bound epochs / epochs * 2 ^ (depth + 1)
    let runs           := extensive.mccfr (extensive.importanceSampling (Strategy.favor line)) epochs
    let exploitability := fun memory => extensive.exploit memory.averageStrategy
    runs.mean exploitability ≤ ε
  :=
    extensive.mean_exploit_favor_le heads zerosum bounded shallow line epochs

end Extensive
