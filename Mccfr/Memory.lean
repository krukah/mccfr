import Mccfr.Table

/-- What CFR accumulates at every infoset: regret, and strategy weight. Rust: `Profile`. -/
structure
  Memory
    (Info : Type*)
    {Edge : Type*}
    [CfrEdge Edge]
    [CfrInfo Info Edge]
  where
    regret : Table Info
    weight : Table Info
