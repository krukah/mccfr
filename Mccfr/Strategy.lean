import Mccfr.Simplex
import Mccfr.State.Information.Menu

/-- A policy at every infoset: a behavioral strategy profile. Rust: `Profile::iterated_strategy`. -/
abbrev
  Strategy
    (Info : Type*)
    {Edge : Type*}
    [CfrEdge Edge]
    [CfrInfo Info Edge]
  :
    Type _
  :=
    ∀ info : Info, Simplex (Menu info)
