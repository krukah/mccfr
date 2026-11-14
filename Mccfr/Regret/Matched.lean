import Mccfr.Regret.CumRegret
import Mccfr.Regret.IteratedStrategy
namespace Regret

variable
  {Edge : Type*}
  [CfrEdge Edge]
  [Nonempty Edge]

/-- Every policy is regret matching on the regret before it. -/
def
  Matched
    (policies : ℕ → Simplex Edge)
    (cfactual : ℕ → Weights Edge)
  :
    Prop
  :=
    ∀ t, policies t = iteratedStrategy (cumRegret policies cfactual t)

end Regret
