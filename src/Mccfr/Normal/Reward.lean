import Mccfr.Weights
namespace Normal

/-- A two-player zero-sum game's rewards to the row player, as Mathlib's `Matrix`, so `Matrix.mulVec` and
transposes come with their lemmas. The column player's are the negated transpose (`Reward.flip`), so the
game is zero-sum by construction. -/
abbrev
  Reward
    (Row : Type*)
    (Col : Type*)
  :=
    Matrix Row Col ℝ

end Normal
