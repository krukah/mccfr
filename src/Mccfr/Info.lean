import Mathlib
import Style

/-- What a player knows when it acts: its menu of edges, and which player it is. Rust: `CfrInfo`. -/
class
  Info
    (I : Type*)
    (E : outParam Type*)
    (P : outParam Type*)
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
  where
    menu     : I → Finset E
    player   : I → P
    nonempty : ∀ info, (menu info).Nonempty
