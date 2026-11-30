import Mccfr.Memory
import Mccfr.Strategy

/-- A run of CFR with its history: the memory, and the strategy each past epoch played. -/
structure
  Trace
    (Info : Type*)
    {Edge : Type*}
    [Fintype Edge]
    [CfrInfo Info Edge]
  where
    memory : Memory Info
    played : ℕ → Strategy Info
