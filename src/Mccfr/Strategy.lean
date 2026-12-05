import Mccfr.Simplex
import Mccfr.Info.Each

/-- A policy at every infoset: a behavioral strategy profile. Rust: `Profile::iterated_strategy`. -/
abbrev
  Strategy
    (I : Type*)
    {E : Type*}
    {P : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
  :
    Type _
  :=
    Each I Simplex
