import Mccfr.Extensive.Trace.Azuma

namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Info I E P]

/-- **Headline.** Except with probability `risk`, MCCFR's average strategy is exploitable by at most
`ε = O(√(log (1 / risk) / epochs))`.

[Farina et al. 2020], Propositions 1 and 2, by Azuma and Hoeffding, with external sampling. `ε` is the confidence
bound over `epochs`. -/
theorem
  mccfr_external_exploit_with_high_probability
    {bound     : ℝ}
    {risk      : ℝ}
    [Fintype I]
    [DecidableEq E]
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
    (risky     : 0 < risk)
    (unit      : risk ≤ 1)
  :
    let ε              := Extensive.summedConfidence I bound epochs risk / epochs
    let runs           := extensive.mccfrExternal epochs
    let exploitability := fun memory => extensive.exploit memory.averageStrategy
    runs.prob (fun memory => ε < exploitability memory) ≤ risk
  :=
    Extensive.prob_lt_exploit_le extensive heads zerosum bounded epochs risky unit

end Extensive
