import Mccfr.Weights
namespace Normal

/-- A game as one seat sees it: that seat's payoff for each pair of edges, as
Mathlib's `Matrix`, so `Matrix.mulVec`, `Matrix.vecMul` and transposes come with their lemmas. -/
abbrev
  View
    (Row : Type*)
    (Col : Type*)
  :=
    Matrix Row Col ℝ

end Normal
