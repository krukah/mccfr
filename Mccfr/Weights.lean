import Mccfr.State.Spec.CfrEdge
import Mccfr.Utility

/-- Utility that is non-negative on every edge. Rust: `Profile::cum_weight`. -/
structure
  Weights
    (Edge : Type*)
    [CfrEdge Edge]
  where
    density : Utility Edge
    semipos : ∀ e, density e ≥ 0
