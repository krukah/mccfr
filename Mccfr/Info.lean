import Mathlib
import Style.Allowlist

/-- What a seat knows when it acts: its menu of edges, and whose it is. I ≃ X × Y. Rust: `CfrInfo`. -/
class
  Info
    (I : Type*)
    (E : outParam Type*)
    [Fintype E]
  where
    menu     : I → Finset E
    seat     : I → Fin 2
    nonempty : ∀ info, (menu info).Nonempty
