import Mccfr.Player

/-- What a player knows when it acts: its menu of edges, and whose it is. I ≃ X × Y. Rust: `CfrInfo`. -/
class
  Info
    (I : Type*)
    (E : outParam Type*)
    [Fintype E]
  where
    menu     : I → Finset E
    player     : I → Player
    nonempty : ∀ info, (menu info).Nonempty
