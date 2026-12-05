import Mccfr.Simplex
import Mccfr.State.Information.Menu

/-- A policy at every infoset: a behavioral strategy profile. Rust: `Profile::iterated_strategy`. -/
abbrev
  Strategy
    (I : Type*)
    {E : Type*}
    [Fintype E]
    [Info I E]
  :
    Type _
  :=
    ∀ info : I, Simplex (Menu info)
