import Mccfr.Nonzero

/-- A measure that sums to one. Rust: `Over<E, Policy>`. -/
structure
  Simplex
    (Edge : Type*)
    [CfrEdge Edge]
  extends
    Nonzero Edge
  where
    unitary : ∑ e, density e = 1
    nonzero := fun zero => by simp [zero] at unitary
