import Mccfr.Measure

/-- A measure that sums to one. Rust: `Over<E, Policy>`. -/
structure
  Simplex
    (Edge : Type*)
    [CfrEdge Edge]
  extends
    Measure Edge
  where
    unitary : ∑ e, density e = 1
