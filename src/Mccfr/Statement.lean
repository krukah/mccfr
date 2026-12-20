import Mccfr.Extensive.Accumulates.Nash
import Mccfr.Extensive.Trace.Converge

namespace Statement

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Info I E P]

/-- **Main headline.** Vanilla CFR's average strategy is `ε`-Nash, `ε = O(1 / √epochs)`.

[Zinkevich et al. 2007], Theorems 2 to 4. In a two-player zero-sum game with perfect recall and rewards within `bound`,
`ε` is the regret bound over `epochs`. As an audit of these definitions against an independently built library, the
package in `bridge/` compiles every `Game` to an extensive-form game of elazarg/GameTheory, proves that value, exact
Nash, exploitability and counterfactual regret agree there, and restates this theorem and
`mccfr_external_exploit_in_expectation` over GameTheory's objects; `bridge/FINDINGS.md` records where the two libraries'
definitions differ. -/
theorem
  cfr_vanilla_nash
    {bound     : ℝ}
    [Fintype I]
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    let ε       := Extensive.summedBlackwell I bound epochs / epochs
    let average := (extensive.cfrVanilla epochs).averageStrategy
    extensive.IsNash ε average
  :=
    Extensive.isNash_averageStrategy extensive heads zerosum bounded epochs

/-- **Main headline.** MCCFR's average strategy has expected exploitability `O(1 / √epochs)`.

[Lanctot et al. 2009], with external sampling. In a two-player zero-sum game with perfect recall and rewards within
`bound`, the expected exploitability is at most the expected bound over `epochs`. The bound is in expectation over
the sampling; `mccfr_external_exploit_with_high_probability` is its high-probability form. -/
theorem
  mccfr_external_exploit_in_expectation
    {bound     : ℝ}
    [Fintype I]
    [DecidableEq E]
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    let ε              := Extensive.summedRate I bound epochs / epochs
    let runs           := extensive.mccfrExternal epochs
    let exploitability := fun memory => extensive.exploit memory.averageStrategy
    runs.mean exploitability ≤ ε
  :=
    Extensive.mean_exploit_le extensive heads zerosum bounded epochs

end Statement
