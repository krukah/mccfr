import Mccfr.Weights

/-- Weights that sum to one. Rust: `Over<E, Policy>`. -/
structure
  Simplex
    (Edge : Type*)
    [CfrEdge Edge]
  extends
    Weights Edge
  where
    unitary : ∑ e, density e = 1
