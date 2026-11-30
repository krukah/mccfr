import Mathlib
import Mccfr.Weights

/-- Weights that are non-negative on every edge. Rust: `Profile::cum_weight`. -/
structure
  Measure
    (Edge : Type*)
    [Fintype Edge]
  where
    density : Weights Edge
    semipos : ∀ e, density e ≥ 0
