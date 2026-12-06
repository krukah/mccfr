import Mccfr.Extensive.Trace.Converge
import Mccfr.Simplex.Prob
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [Fintype I]
  [DecidableEq I]
  [DecidableEq E]

/-- MCCFR with external sampling converges to Nash in probability, with the polynomial tail of
[Lanctot et al. 2009], Theorem 4: by Markov's inequality, the average strategy is exploitable by `epsilon` or more
with probability at most the expected bound over `epsilon`. -/
theorem
  prob_exploit_le
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
    {epsilon   : ℝ}
    (positive  : 0 < epsilon)
  :
    (extensive.train epochs).prob (fun memory => epsilon ≤ extensive.exploit memory.average) ≤
    (∑ player, rate I bound epochs player) / epochs / epsilon
  :=
    by
    have markov := (extensive.train epochs).mul_prob_le_mean
      (fun memory => extensive.exploit_nonneg bounded memory.average)
      epsilon
    rw [
      le_div_iff₀ positive,
      mul_comm
    ]
    exact markov.trans (extensive.mean_exploit_le heads zerosum bounded epochs)

end Extensive
