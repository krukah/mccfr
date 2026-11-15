import Mccfr.State.Spec.CfrEdge

/-- What a seat knows when it acts: its menu of edges, and whose it is. Rust: `CfrInfo`. -/
class
  CfrInfo
    (Info : Type*)
    (Edge : outParam Type*)
    [CfrEdge Edge]
  where
    menu     : Info → Finset Edge
    seat     : Info → Fin 2
    nonempty : ∀ info, (menu info).Nonempty
