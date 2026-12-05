import Mccfr.Weights
namespace Normal

/-- A two-player zero-sum game as the row player sees it, as Mathlib's `Matrix`, so `Matrix.mulVec` and
transposes come with their lemmas. The column player's is the negated transpose (`Game.flip`), so the
game is zero-sum by construction. -/
abbrev
  Game
    (Row : Type*)
    (Col : Type*)
  :=
    Matrix Row Col ℝ

end Normal
