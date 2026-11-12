import Mathlib

/-- An action or chance outcome in the game tree. Rust: `CfrEdge`. -/
class
  CfrEdge
    (Edge : Type*)
  extends
    Fintype Edge
