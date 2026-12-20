import Mccfr.Extensive.OutcomeSampling.Converge

namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Info I E P]

/-- **Headline.** MCCFR with outcome sampling converges like external sampling, `1 / floor` times slower.

[Lanctot et al. 2009], Theorem 5, in expectation. If the exploration reaches every one of a player's own histories with
probability at least `floor`, the expected exploitability is at most `mccfr_external_exploit_in_expectation`'s bound
over `floor`. -/
theorem
  mccfr_outcome_exploit_in_expectation
    {bound     : ℝ}
    {explore   : Strategy I → Strategy I}
    {floor     : ℝ}
    [Fintype I]
    [DecidableEq E]
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (positive  : 0 < floor)
    (unit      : floor ≤ 1)
    (explores  : ∀ strategy info a, floor ≤ (explore strategy).reach (⟨info, a⟩ :: extensive.past info))
    (epochs    : ℕ)
    [NeZero epochs]
  :
    let ε              := Extensive.summedRate I bound epochs / epochs / floor
    let runs           := extensive.mccfr (extensive.outcomeSampling explore) epochs
    let exploitability := fun memory => extensive.exploit memory.averageStrategy
    runs.mean exploitability ≤ ε
  :=
    Extensive.mean_exploit_outcomeSampling_le extensive heads zerosum bounded positive unit explores epochs

end Extensive
