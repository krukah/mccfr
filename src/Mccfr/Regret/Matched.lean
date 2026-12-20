import Mccfr.Regret.CumulativeRegret
import Mccfr.Regret.Matching
namespace Regret

variable
  [Fintype E]
  [Nonempty E]

/-- Every policy is regret matching on the regret before it. -/
def
  Matched
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
  :
    Prop
  :=
    ∀ t, policies t = matching (cumulativeRegret policies counterfactual t)

/-- Regret matching on any running sum of the instantaneous regrets is regret matching: the sum is the cumulative
regret. -/
theorem
  matched_of_eq_matching
    {policies       : ℕ → Simplex E}
    {counterfactual : ℕ → Weights E}
    (regret         : ℕ → Weights E)
    (zero           : regret 0 = 0)
    (succ           : ∀ t, regret (t + 1) = regret t + instantaneousRegret (policies t) (counterfactual t))
    (played         : ∀ t, policies t = matching (regret t))
  :
    Matched policies counterfactual
  :=
    fun t => (played t).trans (congrArg matching (eq_cumulativeRegret policies counterfactual regret zero succ t))

end Regret
