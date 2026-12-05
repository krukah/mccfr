import Mathlib

/-- A value per edge, of any sign. Rust: `Utility`, per edge. -/
abbrev
  Weights
    (E : Type*)
  :=
    E → ℝ
