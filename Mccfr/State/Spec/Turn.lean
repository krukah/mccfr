import Mathlib

/-- Who acts at a node. Rust: `CfrTurn`, whose seats come from `From<usize>`. -/
inductive
  Turn
    (players : ℕ)
  where
  | choice (seat : Fin players)
  | chance
  | terminal
