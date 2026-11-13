import Mccfr.State.Spec.CfrEdge

/-- A distribution over edges. Rust: `Over<E, Policy>`. -/
structure
  Policy
    (Edge : Type*)
    [CfrEdge Edge]
  where
    density : Edge → ℝ
    semipos : ∀ e, density e ≥ 0
    unitary : ∑ e, density e = 1
