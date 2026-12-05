import Mccfr.Table

/-- What CFR accumulates at every infoset: regret, and strategy weight. Rust: `Profile`. -/
structure
  Memory
    (I : Type*)
    {E : Type*}
    [Fintype E]
    [Info I E]
  where
    regret : Table I
    weight : Table I
