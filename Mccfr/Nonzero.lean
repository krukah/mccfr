import Mccfr.Measure

/-- A measure with some weight. -/
structure
  Nonzero
    (Edge : Type*)
    [Fintype Edge]
  extends
    Measure Edge
  where
    nonzero : density ≠ 0
