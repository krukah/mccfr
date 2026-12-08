import Mccfr.Regret.CumRegret
import Mccfr.Regret.Current
namespace Regret

variable
  {E : Type*}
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
    ∀ t, policies t = current (cumRegret policies counterfactual t)

/-- Regret matching on any running sum of the gains is regret matching: the sum is the cumulative regret. -/
theorem
  matched_of_eq_current
    {policies       : ℕ → Simplex E}
    {counterfactual : ℕ → Weights E}
    (regret         : ℕ → Weights E)
    (zero           : regret 0 = 0)
    (succ           : ∀ t, regret (t + 1) = regret t + gain (policies t) (counterfactual t))
    (played         : ∀ t, policies t = current (regret t))
  :
    Matched policies counterfactual
  :=
    fun t => (played t).trans (congrArg current (eq_cumRegret policies counterfactual regret zero succ t))

end Regret
