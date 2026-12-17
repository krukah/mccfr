import Mccfr.Regret.Floored
import Mccfr.Regret.Current
namespace Regret

variable
  {E : Type*}
  [Fintype E]
  [Nonempty E]

/-- Regret matching+ [Tammelin et al. 2015]: every policy is regret matching on the floored regret before it. -/
def
  MatchedPlus
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
  :
    Prop
  :=
    ∀ t, policies t = current (floored policies counterfactual t)

/-- Regret matching on any running floored sum of the gains is regret matching+: the sum is the floored regret. -/
theorem
  matchedPlus_of_eq_current
    {policies       : ℕ → Simplex E}
    {counterfactual : ℕ → Weights E}
    (regret         : ℕ → Weights E)
    (zero           : regret 0 = 0)
    (succ           : ∀ t, regret (t + 1) = (regret t + gain (policies t) (counterfactual t))⁺)
    (played         : ∀ t, policies t = current (regret t))
  :
    MatchedPlus policies counterfactual
  :=
    by
    have same : ∀ t, regret t = floored policies counterfactual t := by
      intro t
      induction t with
      | zero =>
        exact zero
      | succ epoch previous =>
        rw [succ, previous, floored_succ]
    intro t
    rw [played, same]

end Regret
