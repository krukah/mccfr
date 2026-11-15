import Mccfr.Simplex

universe u

/-- A finite random variable: a value at each point of a finite space, drawn by a simplex. -/
structure
  Lottery
    (Value : Type*)
  where
    Space : Type u
    [edge : CfrEdge Space]
    odds  : Simplex Space
    value : Space → Value

attribute [instance] Lottery.edge
