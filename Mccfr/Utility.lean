import Mathlib

/-- A value per edge. Rust: `Utility`, per edge. -/
abbrev
  Utility
    (Edge : Type*)
  :=
    Edge → ℝ
