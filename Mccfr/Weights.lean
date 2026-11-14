import Mathlib

/-- A value per edge, of any sign. Rust: `Utility`, per edge. -/
abbrev
  Weights
    (Edge : Type*)
  :=
    Edge → ℝ
