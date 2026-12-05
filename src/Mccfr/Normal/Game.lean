import Mccfr.Weights
namespace Normal

/-- A two-seat zero-sum game as the row seat sees it, as Mathlib's `Matrix`, so `Matrix.mulVec` and
transposes come with their lemmas. The column seat's is the negated transpose (`Game.flip`), so the
game is zero-sum by construction. -/
abbrev
  Game
    (Row : Type*)
    (Col : Type*)
  :=
    Matrix Row Col ℝ

end Normal
