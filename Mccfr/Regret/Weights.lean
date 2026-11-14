import Mccfr.Utility
import Mccfr.Weights
namespace Regret

variable
  {Edge : Type*}
  [CfrEdge Edge]

/-- Positive regret, the weights regret matching normalizes. Rust: `Profile::regret`. -/
noncomputable def
  weights
    (regret : Utility Edge)
  :
    Weights Edge
  where
    density   := regret⁺
    semipos e := by exact posPart_nonneg regret e

end Regret
