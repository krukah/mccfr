import Mccfr.Simplex

/-- A finite random variable: finitely many values, each with a probability.
Mathlib's standard simplex over the values, so it is a monad (`single`, `map`,
`join`) whose weights are non-negative, sum to one and are each `≤ 1`. -/
abbrev
  Lottery
    (Value : Type*)
  :=
    Convexity.StdSimplex ℝ Value
