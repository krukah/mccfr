import Mccfr.State.Spec.CfrEdge

/-- Non-negative weights over edges. Rust: `Profile::cum_weight`. -/
structure
  Weights
    (Edge : Type*)
    [CfrEdge Edge]
  where
    density : Edge → ℝ
    semipos : ∀ e, density e ≥ 0
