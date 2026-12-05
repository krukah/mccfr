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
    (policies : ℕ → Simplex E)
    (cfactual : ℕ → Weights E)
  :
    Prop
  :=
    ∀ t, policies t = current (cumRegret policies cfactual t)

end Regret
