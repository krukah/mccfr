import Mccfr.Measure
namespace Regret

variable
  {Edge : Type*}
  [CfrEdge Edge]

/-- Positive regret, the measure regret matching normalizes. Rust: `Profile::regret`. -/
noncomputable def
  measure
    (regret : Weights Edge)
  :
    Measure Edge
  where
    density   := regret⁺
    semipos e := by exact posPart_nonneg regret e

end Regret
