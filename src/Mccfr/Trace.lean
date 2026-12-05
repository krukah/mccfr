import Mccfr.Memory
import Mccfr.Strategy

/-- A run of CFR with its history: the memory, and the strategy each past epoch played. -/
structure
  Trace
    (I : Type*)
    {E : Type*}
    [Fintype E]
    [Info I E]
  where
    memory : Memory I
    played : ℕ → Strategy I
