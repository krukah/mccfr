import Mccfr.Seat

/-- What a seat knows when it acts: its menu of edges, and whose it is. I ≃ X × Y. Rust: `CfrInfo`. -/
class
  Info
    (I : Type*)
    (E : outParam Type*)
    [Fintype E]
  where
    menu     : I → Finset E
    seat     : I → Seat
    nonempty : ∀ info, (menu info).Nonempty
